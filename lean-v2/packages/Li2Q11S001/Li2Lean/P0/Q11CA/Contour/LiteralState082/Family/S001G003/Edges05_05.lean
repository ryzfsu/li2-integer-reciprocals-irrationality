/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G003.Coordinates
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
def q11EdgeS001G003082P05U : Rat := ((239102802948549667093 : Rat) / 156424060721274222500)
def q11EdgeS001G003082P05LogArgument : Rat := ((57312774101045807346617522614241127070649 : Rat) / 24468486772532885033823204042979506250000)
def q11EdgeS001G003082P05AtanArgument : Rat := ((239102802948549667093 : Rat) / 11942517456250000000)
theorem q11EdgeS001G003082P05U_exact : q11EdgeS001G003082X - pinnedEdge 5 = q11EdgeS001G003082P05U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751947712159329223561 : Int) * 32 - (28 : Int) * 312848121442548445000) * (156424060721274222500 : Int) = (239102802948549667093 : Int) * 312848121442548445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G003082X - pinnedEdge 5) = N3.frac (239102802948549667093) (156424060721274222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082P05U = N3.frac (239102802948549667093) (156424060721274222500) := rfl
  have hInt9 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (239102802948549667093 : Int) * 156424060721274222500 = (239102802948549667093 : Int) * 156424060721274222500 := rfl
  have hBridge12 : (q11EdgeS001G003082X - pinnedEdge 5) = q11EdgeS001G003082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G003082P05LogArgument_exact : q11EdgeS001G003082P05U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082P05LogArgument := by
  have hBridge1 : q11EdgeS001G003082P05U = N3.frac (239102802948549667093) (156424060721274222500) := rfl
  have hInt2 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239102802948549667093 : Int) * (239102802948549667093 : Int) * (24468486772532885033823204042979506250000 : Int) = (57170150377852971375953460114241127070649 : Int) * 156424060721274222500 * 156424060721274222500 := rfl
  have hBridge6 : (q11EdgeS001G003082P05U * q11EdgeS001G003082P05U) = N3.frac (57170150377852971375953460114241127070649) (24468486772532885033823204042979506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05U ^ 2) = (q11EdgeS001G003082P05U * q11EdgeS001G003082P05U) := pow_two q11EdgeS001G003082P05U
  have hBridge8 : (q11EdgeS001G003082P05U ^ 2) = N3.frac (57170150377852971375953460114241127070649) (24468486772532885033823204042979506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt10 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4777006982500000 : Int) * (4777006982500000 : Int) * (3914957883605261605411712646876721 : Int) = (22819795710853755306250000000000 : Int) * 62569624288509689 * 62569624288509689 := rfl
  have hBridge14 : (q11EdgeS001G003082Y * q11EdgeS001G003082Y) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G003082Y ^ 2) = (q11EdgeS001G003082Y * q11EdgeS001G003082Y) := pow_two q11EdgeS001G003082Y
  have hBridge16 : (q11EdgeS001G003082Y ^ 2) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := hBridge15.trans hBridge14
  have hInt17 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((57170150377852971375953460114241127070649 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 24468486772532885033823204042979506250000) * (24468486772532885033823204042979506250000 : Int) = (57312774101045807346617522614241127070649 : Int) * 24468486772532885033823204042979506250000 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082P05U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (57312774101045807346617522614241127070649) (24468486772532885033823204042979506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082P05LogArgument = N3.frac (57312774101045807346617522614241127070649) (24468486772532885033823204042979506250000) := rfl
  have hInt23 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57312774101045807346617522614241127070649 : Int) * 24468486772532885033823204042979506250000 = (57312774101045807346617522614241127070649 : Int) * 24468486772532885033823204042979506250000 := rfl
  have hBridge26 : ((q11EdgeS001G003082P05U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082P05AtanArgument_exact : q11EdgeS001G003082P05U / q11EdgeS001G003082Y = q11EdgeS001G003082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G003082P05U = N3.frac (239102802948549667093) (156424060721274222500) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11942517456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (239102802948549667093 : Int) * 62569624288509689 * (11942517456250000000 : Int) = (239102802948549667093 : Int) * 156424060721274222500 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082P05U / q11EdgeS001G003082Y) = N3.frac (239102802948549667093) (11942517456250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082P05AtanArgument = N3.frac (239102802948549667093) (11942517456250000000) := rfl
  have hInt10 : (11942517456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11942517456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239102802948549667093 : Int) * 11942517456250000000 = (239102802948549667093 : Int) * 11942517456250000000 := rfl
  have hBridge13 : (q11EdgeS001G003082P05U / q11EdgeS001G003082Y) = q11EdgeS001G003082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082P05LogK : Int := 1
def q11EdgeS001G003082P05LogDown : Rat := ((1287698379757 : Rat) / 1099511627776)
def q11EdgeS001G003082P05LogUp : Rat := ((643849189879 : Rat) / 549755813888)
def q11EdgeS001G003082P05LogY : Rat := ((188186751981 : Rat) / 2387210007533)
theorem q11EdgeS001G003082P05LogK_exact : logRed q11EdgeS001G003082P05LogArgument = q11EdgeS001G003082P05LogK := by
  have hBridge1 : q11EdgeS001G003082P05LogArgument = N3.frac (57312774101045807346617522614241127070649) (24468486772532885033823204042979506250000) := rfl
  have hInt2 : (24468486772532885033823204042979506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12164555669417211503013546667388780618151 : Int) * 57312774101045807346617522614241127070649 + (28493156834836615958748814178043183418171 : Int) * 24468486772532885033823204042979506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082P05LogArgument.num = (57312774101045807346617522614241127070649 : Int) ∧ q11EdgeS001G003082P05LogArgument.den = (24468486772532885033823204042979506250000 : Nat) := N3.canonical hInt2 (-12164555669417211503013546667388780618151) (28493156834836615958748814178043183418171) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57312774101045807346617522614241127070649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57312774101045807346617522614241127070649 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57312774101045807346617522614241127070649 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24468486772532885033823204042979506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24468486772532885033823204042979506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24468486772532885033823204042979506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48936973545065770067646408085959012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57312774101045807346617522614241127070649 : Int) * 1 * (48936973545065770067646408085959012500000 : Int) = (57312774101045807346617522614241127070649 : Int) * 24468486772532885033823204042979506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G003082P05LogArgument / pow2z (1 : Int)) = N3.frac (57312774101045807346617522614241127070649) (48936973545065770067646408085959012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (48936973545065770067646408085959012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48936973545065770067646408085959012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57312774101045807346617522614241127070649 : Int) * 3 ≤ (4 : Int) * 48936973545065770067646408085959012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23809571877125658230733064501112668788053 rfl
  have hBridge42 : (q11EdgeS001G003082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (48936973545065770067646408085959012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48936973545065770067646408085959012499999 rfl
  have hInt45 : (2 : Int) * 48936973545065770067646408085959012500000 ≤ (57312774101045807346617522614241127070649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74064375213005881904559751670805356211947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G003082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G003082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57312774101045807346617522614241127070649 : Int) - (Nat.log2 24468486772532885033823204042979506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G003082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G003082P05LogDown_exact : rdn (q11EdgeS001G003082P05LogArgument / pow2z q11EdgeS001G003082P05LogK) = q11EdgeS001G003082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G003082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P05LogArgument = N3.frac (57312774101045807346617522614241127070649) (24468486772532885033823204042979506250000) := rfl
  have hInt10 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48936973545065770067646408085959012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57312774101045807346617522614241127070649 : Int) * 1 * (48936973545065770067646408085959012500000 : Int) = (57312774101045807346617522614241127070649 : Int) * 24468486772532885033823204042979506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P05LogArgument / pow2z q11EdgeS001G003082P05LogK) = N3.frac (57312774101045807346617522614241127070649) (48936973545065770067646408085959012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48936973545065770067646408085959012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1287698379757 : Int) * 48936973545065770067646408085959012500000 ≤ (57312774101045807346617522614241127070649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6686201509743758598508566652430580246624 rfl
  have hInt18 : (57312774101045807346617522614241127070649 : Int) * 1099511627776 < ((1287698379757 : Int)+1) * 48936973545065770067646408085959012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42250772035322011469137841433528432253375 rfl
  have hBridge19 : (rdn (q11EdgeS001G003082P05LogArgument / pow2z q11EdgeS001G003082P05LogK)) = N3.frac (1287698379757) 1099511627776 := root129_rdn_cert (1287698379757 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P05LogDown = N3.frac (1287698379757) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287698379757 : Int) * 1099511627776 = (1287698379757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G003082P05LogArgument / pow2z q11EdgeS001G003082P05LogK)) = q11EdgeS001G003082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P05LogUp_exact : rup (q11EdgeS001G003082P05LogArgument / pow2z q11EdgeS001G003082P05LogK) = q11EdgeS001G003082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G003082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P05LogArgument = N3.frac (57312774101045807346617522614241127070649) (24468486772532885033823204042979506250000) := rfl
  have hInt10 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48936973545065770067646408085959012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57312774101045807346617522614241127070649 : Int) * 1 * (48936973545065770067646408085959012500000 : Int) = (57312774101045807346617522614241127070649 : Int) * 24468486772532885033823204042979506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P05LogArgument / pow2z q11EdgeS001G003082P05LogK) = N3.frac (57312774101045807346617522614241127070649) (48936973545065770067646408085959012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48936973545065770067646408085959012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1287698379758 : Int)-1) * 48936973545065770067646408085959012500000 < (57312774101045807346617522614241127070649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6686201509743758598508566652430580246623 rfl
  have hInt18 : (57312774101045807346617522614241127070649 : Int) * 1099511627776 ≤ (1287698379758 : Int) * 48936973545065770067646408085959012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42250772035322011469137841433528432253376 rfl
  have hBridge19 : (rup (q11EdgeS001G003082P05LogArgument / pow2z q11EdgeS001G003082P05LogK)) = N3.frac (1287698379758) 1099511627776 := root129_rup_cert (1287698379758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P05LogUp = N3.frac (643849189879) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287698379758 : Int) * 549755813888 = (643849189879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G003082P05LogArgument / pow2z q11EdgeS001G003082P05LogK)) = q11EdgeS001G003082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P05LogY_exact : logCoordinate q11EdgeS001G003082P05LogDown = q11EdgeS001G003082P05LogY := by
  have hBridge1 : q11EdgeS001G003082P05LogDown = N3.frac (1287698379757) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1287698379757 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (188186751981 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082P05LogDown - (1 : Rat)) = N3.frac (188186751981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1287698379757 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2387210007533 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082P05LogDown + (1 : Rat)) = N3.frac (2387210007533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188186751981 : Int) * 1099511627776 * (2387210007533 : Int) = (188186751981 : Int) * 1099511627776 * (2387210007533 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082P05LogDown - (1 : Rat)) / (q11EdgeS001G003082P05LogDown + (1 : Rat))) = N3.frac (188186751981) (2387210007533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082P05LogDown = ((q11EdgeS001G003082P05LogDown - (1 : Rat)) / (q11EdgeS001G003082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082P05LogDown = N3.frac (188186751981) (2387210007533) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hInt23 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188186751981 : Int) * 2387210007533 = (188186751981 : Int) * 2387210007533 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082P05LogDown = q11EdgeS001G003082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082P05LogH0 : Rat := ((2318830730336839158473828785616215570656686646413252743904319293065951322388345993136547621688239080364873217299135583058758508 : Rat) / 2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865)
def q11EdgeS001G003082P05LogH1 : Rat := ((407576602090150514139771877719521948132034434684921941541029971165252702574997454738920348274537405889 : Rat) / 1218167463565421158832837391740393675004921182835178437072364586605862268735516201051462427938185168355)
def q11EdgeS001G003082P05LogH2 : Rat := ((14314207286377266653826443370562926031225433950671711417518841300043854094688 : Rat) / 71253218809247871131213097084051710780574650560660946394985596450022042643065)
def q11EdgeS001G003082P05LogH3 : Rat := ((358971419856303902498279974030819900254361471419815 : Rat) / 2500651844280305902897611419433052906373890653285917)
def q11EdgeS001G003082P05LogH4 : Rat := ((63005216103313190751026228 : Rat) / 564178390386504885757862811)
def q11EdgeS001G003082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P05LogP1 : Rat := ((35414253621158407424361 : Rat) / 5698771620065705916746089)
def q11EdgeS001G003082P05LogP2 : Rat := ((1254169359543731373044564748634454685936258321 : Rat) / 32475997977666310427241706745883803978881696795921)
def q11EdgeS001G003082P05LogP3 : Rat := ((44415471782767509423652586384643951231480033378366560191451164357881 : Rat) / 185073295608436028912241810607926521507986105352366094532430120649407902969)
def q11EdgeS001G003082P05LogP4 : Rat := ((1572940782418333336494627104490667950477256686415635663514879206783012398133947413641739041 : Rat) / 1054690444645386284703755317524150367969628729727427218244471503554859107130317057187413357522238241)
def q11EdgeS001G003082P05LogP5 : Rat := ((55704523799626199996755123678913840229835342211836979740052714838768871857249572551182670121944122817689708177801 : Rat) / 6010439973899607725755766251096045421144012480052769906701889791388851550722559260602229153049319307896054618495542962989449)
def q11EdgeS001G003082P05LogP6 : Rat := ((1972734133685816841821910138592337153406068484356165589647771612016786041220660652200511646451909213674472348971634052708364175046810161 : Rat) / 34252124747367546705202116730448181382557991809138411786835991445821680856246270863983930688843293026482544234723537228578122007196676998594119014961)
theorem q11EdgeS001G003082P05LogH6_exact : hsum (q11EdgeS001G003082P05LogY ^ 2) 6 0 = q11EdgeS001G003082P05LogH6 := by
  have hBridge1 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hInt2 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188186751981 : Int) * (188186751981 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 2387210007533 * 2387210007533 := rfl
  have hBridge6 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05LogY ^ 2) = (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) := pow_two q11EdgeS001G003082P05LogY
  have hBridge8 : (q11EdgeS001G003082P05LogY ^ 2) = N3.frac (35414253621158407424361) (5698771620065705916746089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082P05LogH5_exact : hsum (q11EdgeS001G003082P05LogY ^ 2) 5 1 = q11EdgeS001G003082P05LogH5 := by
  have hBridge1 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hInt2 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188186751981 : Int) * (188186751981 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 2387210007533 * 2387210007533 := rfl
  have hBridge6 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05LogY ^ 2) = (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) := pow_two q11EdgeS001G003082P05LogY
  have hBridge8 : (q11EdgeS001G003082P05LogY ^ 2) = N3.frac (35414253621158407424361) (5698771620065705916746089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35414253621158407424361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5698771620065705916746089 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH6)) = q11EdgeS001G003082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P05LogY ^ 2) 5 0 q11EdgeS001G003082P05LogH6 q11EdgeS001G003082P05LogH5 q11EdgeS001G003082P05LogH6_exact hBridge32
theorem q11EdgeS001G003082P05LogH4_exact : hsum (q11EdgeS001G003082P05LogY ^ 2) 4 2 = q11EdgeS001G003082P05LogH4 := by
  have hBridge1 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hInt2 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188186751981 : Int) * (188186751981 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 2387210007533 * 2387210007533 := rfl
  have hBridge6 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05LogY ^ 2) = (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) := pow_two q11EdgeS001G003082P05LogY
  have hBridge8 : (q11EdgeS001G003082P05LogY ^ 2) = N3.frac (35414253621158407424361) (5698771620065705916746089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P05LogH4 = N3.frac (63005216103313190751026228) (564178390386504885757862811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62686487820722765084206979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35414253621158407424361 : Int) * (1 : Int) * (62686487820722765084206979 : Int) = (35414253621158407424361 : Int) * 5698771620065705916746089 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH5) = N3.frac (35414253621158407424361) (62686487820722765084206979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62686487820722765084206979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564178390386504885757862811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62686487820722765084206979 + (35414253621158407424361 : Int) * 9) * (564178390386504885757862811 : Int) = (63005216103313190751026228 : Int) * 9 * 62686487820722765084206979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH5)) = N3.frac (63005216103313190751026228) (564178390386504885757862811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564178390386504885757862811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564178390386504885757862811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63005216103313190751026228 : Int) * 564178390386504885757862811 = (63005216103313190751026228 : Int) * 564178390386504885757862811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH5)) = q11EdgeS001G003082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P05LogY ^ 2) 4 1 q11EdgeS001G003082P05LogH5 q11EdgeS001G003082P05LogH4 q11EdgeS001G003082P05LogH5_exact hBridge32
theorem q11EdgeS001G003082P05LogH3_exact : hsum (q11EdgeS001G003082P05LogY ^ 2) 3 3 = q11EdgeS001G003082P05LogH3 := by
  have hBridge1 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hInt2 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188186751981 : Int) * (188186751981 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 2387210007533 * 2387210007533 := rfl
  have hBridge6 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05LogY ^ 2) = (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) := pow_two q11EdgeS001G003082P05LogY
  have hBridge8 : (q11EdgeS001G003082P05LogY ^ 2) = N3.frac (35414253621158407424361) (5698771620065705916746089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P05LogH3 = N3.frac (358971419856303902498279974030819900254361471419815) (2500651844280305902897611419433052906373890653285917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P05LogH4 = N3.frac (63005216103313190751026228) (564178390386504885757862811) := rfl
  have hInt19 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564178390386504885757862811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (357235977754329414699658774204721843767698664755131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35414253621158407424361 : Int) * (63005216103313190751026228 : Int) * (357235977754329414699658774204721843767698664755131 : Int) = (247920300282069685517314260871150926666115237812 : Int) * 5698771620065705916746089 * 564178390386504885757862811 := rfl
  have hBridge23 : ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH4) = N3.frac (247920300282069685517314260871150926666115237812) (357235977754329414699658774204721843767698664755131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357235977754329414699658774204721843767698664755131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2500651844280305902897611419433052906373890653285917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 357235977754329414699658774204721843767698664755131 + (247920300282069685517314260871150926666115237812 : Int) * 7) * (2500651844280305902897611419433052906373890653285917 : Int) = (358971419856303902498279974030819900254361471419815 : Int) * 7 * 357235977754329414699658774204721843767698664755131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH4)) = N3.frac (358971419856303902498279974030819900254361471419815) (2500651844280305902897611419433052906373890653285917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2500651844280305902897611419433052906373890653285917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2500651844280305902897611419433052906373890653285917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (358971419856303902498279974030819900254361471419815 : Int) * 2500651844280305902897611419433052906373890653285917 = (358971419856303902498279974030819900254361471419815 : Int) * 2500651844280305902897611419433052906373890653285917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH4)) = q11EdgeS001G003082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P05LogY ^ 2) 3 2 q11EdgeS001G003082P05LogH4 q11EdgeS001G003082P05LogH3 q11EdgeS001G003082P05LogH4_exact hBridge32
theorem q11EdgeS001G003082P05LogH2_exact : hsum (q11EdgeS001G003082P05LogY ^ 2) 2 4 = q11EdgeS001G003082P05LogH2 := by
  have hBridge1 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hInt2 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188186751981 : Int) * (188186751981 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 2387210007533 * 2387210007533 := rfl
  have hBridge6 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05LogY ^ 2) = (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) := pow_two q11EdgeS001G003082P05LogY
  have hBridge8 : (q11EdgeS001G003082P05LogY ^ 2) = N3.frac (35414253621158407424361) (5698771620065705916746089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P05LogH2 = N3.frac (14314207286377266653826443370562926031225433950671711417518841300043854094688) (71253218809247871131213097084051710780574650560660946394985596450022042643065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P05LogH3 = N3.frac (358971419856303902498279974030819900254361471419815) (2500651844280305902897611419433052906373890653285917) := rfl
  have hInt19 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2500651844280305902897611419433052906373890653285917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14250643761849574226242619416810342156114930112132189278997119290004408528613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35414253621158407424361 : Int) * (358971419856303902498279974030819900254361471419815 : Int) * (14250643761849574226242619416810342156114930112132189278997119290004408528613 : Int) = (12712704905538485516764790750516775022100767707904427704344402007889113215 : Int) * 5698771620065705916746089 * 2500651844280305902897611419433052906373890653285917 := rfl
  have hBridge23 : ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH3) = N3.frac (12712704905538485516764790750516775022100767707904427704344402007889113215) (14250643761849574226242619416810342156114930112132189278997119290004408528613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14250643761849574226242619416810342156114930112132189278997119290004408528613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71253218809247871131213097084051710780574650560660946394985596450022042643065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14250643761849574226242619416810342156114930112132189278997119290004408528613 + (12712704905538485516764790750516775022100767707904427704344402007889113215 : Int) * 5) * (71253218809247871131213097084051710780574650560660946394985596450022042643065 : Int) = (14314207286377266653826443370562926031225433950671711417518841300043854094688 : Int) * 5 * 14250643761849574226242619416810342156114930112132189278997119290004408528613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH3)) = N3.frac (14314207286377266653826443370562926031225433950671711417518841300043854094688) (71253218809247871131213097084051710780574650560660946394985596450022042643065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71253218809247871131213097084051710780574650560660946394985596450022042643065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71253218809247871131213097084051710780574650560660946394985596450022042643065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14314207286377266653826443370562926031225433950671711417518841300043854094688 : Int) * 71253218809247871131213097084051710780574650560660946394985596450022042643065 = (14314207286377266653826443370562926031225433950671711417518841300043854094688 : Int) * 71253218809247871131213097084051710780574650560660946394985596450022042643065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH3)) = q11EdgeS001G003082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P05LogY ^ 2) 2 3 q11EdgeS001G003082P05LogH3 q11EdgeS001G003082P05LogH2 q11EdgeS001G003082P05LogH3_exact hBridge32
theorem q11EdgeS001G003082P05LogH1_exact : hsum (q11EdgeS001G003082P05LogY ^ 2) 1 5 = q11EdgeS001G003082P05LogH1 := by
  have hBridge1 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hInt2 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188186751981 : Int) * (188186751981 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 2387210007533 * 2387210007533 := rfl
  have hBridge6 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05LogY ^ 2) = (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) := pow_two q11EdgeS001G003082P05LogY
  have hBridge8 : (q11EdgeS001G003082P05LogY ^ 2) = N3.frac (35414253621158407424361) (5698771620065705916746089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P05LogH1 = N3.frac (407576602090150514139771877719521948132034434684921941541029971165252702574997454738920348274537405889) (1218167463565421158832837391740393675004921182835178437072364586605862268735516201051462427938185168355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P05LogH2 = N3.frac (14314207286377266653826443370562926031225433950671711417518841300043854094688) (71253218809247871131213097084051710780574650560660946394985596450022042643065) := rfl
  have hInt19 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71253218809247871131213097084051710780574650560660946394985596450022042643065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (406055821188473719610945797246797891668307060945059479024121528868620756245172067017154142646061722785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35414253621158407424361 : Int) * (14314207286377266653826443370562926031225433950671711417518841300043854094688 : Int) * (406055821188473719610945797246797891668307060945059479024121528868620756245172067017154142646061722785 : Int) = (506926967225598176275360157574685487909124579954154172302814098877315443275129240588735209491894368 : Int) * 5698771620065705916746089 * 71253218809247871131213097084051710780574650560660946394985596450022042643065 := rfl
  have hBridge23 : ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH2) = N3.frac (506926967225598176275360157574685487909124579954154172302814098877315443275129240588735209491894368) (406055821188473719610945797246797891668307060945059479024121528868620756245172067017154142646061722785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (406055821188473719610945797246797891668307060945059479024121528868620756245172067017154142646061722785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1218167463565421158832837391740393675004921182835178437072364586605862268735516201051462427938185168355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 406055821188473719610945797246797891668307060945059479024121528868620756245172067017154142646061722785 + (506926967225598176275360157574685487909124579954154172302814098877315443275129240588735209491894368 : Int) * 3) * (1218167463565421158832837391740393675004921182835178437072364586605862268735516201051462427938185168355 : Int) = (407576602090150514139771877719521948132034434684921941541029971165252702574997454738920348274537405889 : Int) * 3 * 406055821188473719610945797246797891668307060945059479024121528868620756245172067017154142646061722785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH2)) = N3.frac (407576602090150514139771877719521948132034434684921941541029971165252702574997454738920348274537405889) (1218167463565421158832837391740393675004921182835178437072364586605862268735516201051462427938185168355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1218167463565421158832837391740393675004921182835178437072364586605862268735516201051462427938185168355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1218167463565421158832837391740393675004921182835178437072364586605862268735516201051462427938185168355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (407576602090150514139771877719521948132034434684921941541029971165252702574997454738920348274537405889 : Int) * 1218167463565421158832837391740393675004921182835178437072364586605862268735516201051462427938185168355 = (407576602090150514139771877719521948132034434684921941541029971165252702574997454738920348274537405889 : Int) * 1218167463565421158832837391740393675004921182835178437072364586605862268735516201051462427938185168355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH2)) = q11EdgeS001G003082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P05LogY ^ 2) 1 4 q11EdgeS001G003082P05LogH2 q11EdgeS001G003082P05LogH1 q11EdgeS001G003082P05LogH2_exact hBridge32
theorem q11EdgeS001G003082P05LogH0_exact : hsum (q11EdgeS001G003082P05LogY ^ 2) 0 6 = q11EdgeS001G003082P05LogH0 := by
  have hBridge1 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hInt2 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188186751981 : Int) * (188186751981 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 2387210007533 * 2387210007533 := rfl
  have hBridge6 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05LogY ^ 2) = (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) := pow_two q11EdgeS001G003082P05LogY
  have hBridge8 : (q11EdgeS001G003082P05LogY ^ 2) = N3.frac (35414253621158407424361) (5698771620065705916746089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P05LogH0 = N3.frac (2318830730336839158473828785616215570656686646413252743904319293065951322388345993136547621688239080364873217299135583058758508) (2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P05LogH1 = N3.frac (407576602090150514139771877719521948132034434684921941541029971165252702574997454738920348274537405889) (1218167463565421158832837391740393675004921182835178437072364586605862268735516201051462427938185168355) := rfl
  have hInt19 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1218167463565421158832837391740393675004921182835178437072364586605862268735516201051462427938185168355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35414253621158407424361 : Int) * (407576602090150514139771877719521948132034434684921941541029971165252702574997454738920348274537405889 : Int) * (2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865 : Int) = (4811340385490184057858778944238083516241841592936329824091723381243475360160677804689397764251146824892189178351542307820643 : Int) * 5698771620065705916746089 * 1218167463565421158832837391740393675004921182835178437072364586605862268735516201051462427938185168355 := rfl
  have hBridge23 : ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH1) = N3.frac (4811340385490184057858778944238083516241841592936329824091723381243475360160677804689397764251146824892189178351542307820643) (2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865 + (4811340385490184057858778944238083516241841592936329824091723381243475360160677804689397764251146824892189178351542307820643 : Int) * 1) * (2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865 : Int) = (2318830730336839158473828785616215570656686646413252743904319293065951322388345993136547621688239080364873217299135583058758508 : Int) * 1 * 2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH1)) = N3.frac (2318830730336839158473828785616215570656686646413252743904319293065951322388345993136547621688239080364873217299135583058758508) (2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2318830730336839158473828785616215570656686646413252743904319293065951322388345993136547621688239080364873217299135583058758508 : Int) * 2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865 = (2318830730336839158473828785616215570656686646413252743904319293065951322388345993136547621688239080364873217299135583058758508 : Int) * 2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P05LogY ^ 2) * q11EdgeS001G003082P05LogH1)) = q11EdgeS001G003082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P05LogY ^ 2) 0 5 q11EdgeS001G003082P05LogH1 q11EdgeS001G003082P05LogH0 q11EdgeS001G003082P05LogH1_exact hBridge32
theorem q11EdgeS001G003082P05LogP0_exact : (q11EdgeS001G003082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P05LogP0 := by
  have hBridge1 : q11EdgeS001G003082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082P05LogP1_exact : (q11EdgeS001G003082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P05LogP1 := by
  have hBridge1 : q11EdgeS001G003082P05LogP1 = N3.frac (35414253621158407424361) (5698771620065705916746089) := rfl
  have hBridge2 : q11EdgeS001G003082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hInt4 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188186751981 : Int) * (188186751981 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 2387210007533 * 2387210007533 := rfl
  have hBridge8 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P05LogY ^ 2) = (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) := pow_two q11EdgeS001G003082P05LogY
  have hBridge10 : (q11EdgeS001G003082P05LogY ^ 2) = N3.frac (35414253621158407424361) (5698771620065705916746089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35414253621158407424361 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 1 * 5698771620065705916746089 := rfl
  have hBridge15 : (q11EdgeS001G003082P05LogP0 * (q11EdgeS001G003082P05LogY ^ 2)) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35414253621158407424361 : Int) * 5698771620065705916746089 = (35414253621158407424361 : Int) * 5698771620065705916746089 := rfl
  have hBridge19 : (q11EdgeS001G003082P05LogP0 * (q11EdgeS001G003082P05LogY ^ 2)) = q11EdgeS001G003082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P05LogY ^ 2) 0 q11EdgeS001G003082P05LogP0 q11EdgeS001G003082P05LogP1 q11EdgeS001G003082P05LogP0_exact hBridge19
theorem q11EdgeS001G003082P05LogP2_exact : (q11EdgeS001G003082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P05LogP2 := by
  have hBridge1 : q11EdgeS001G003082P05LogP2 = N3.frac (1254169359543731373044564748634454685936258321) (32475997977666310427241706745883803978881696795921) := rfl
  have hBridge2 : q11EdgeS001G003082P05LogP1 = N3.frac (35414253621158407424361) (5698771620065705916746089) := rfl
  have hBridge3 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hInt4 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188186751981 : Int) * (188186751981 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 2387210007533 * 2387210007533 := rfl
  have hBridge8 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P05LogY ^ 2) = (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) := pow_two q11EdgeS001G003082P05LogY
  have hBridge10 : (q11EdgeS001G003082P05LogY ^ 2) = N3.frac (35414253621158407424361) (5698771620065705916746089) := hBridge9.trans hBridge8
  have hInt11 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32475997977666310427241706745883803978881696795921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35414253621158407424361 : Int) * (35414253621158407424361 : Int) * (32475997977666310427241706745883803978881696795921 : Int) = (1254169359543731373044564748634454685936258321 : Int) * 5698771620065705916746089 * 5698771620065705916746089 := rfl
  have hBridge15 : (q11EdgeS001G003082P05LogP1 * (q11EdgeS001G003082P05LogY ^ 2)) = N3.frac (1254169359543731373044564748634454685936258321) (32475997977666310427241706745883803978881696795921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32475997977666310427241706745883803978881696795921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32475997977666310427241706745883803978881696795921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1254169359543731373044564748634454685936258321 : Int) * 32475997977666310427241706745883803978881696795921 = (1254169359543731373044564748634454685936258321 : Int) * 32475997977666310427241706745883803978881696795921 := rfl
  have hBridge19 : (q11EdgeS001G003082P05LogP1 * (q11EdgeS001G003082P05LogY ^ 2)) = q11EdgeS001G003082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P05LogY ^ 2) 1 q11EdgeS001G003082P05LogP1 q11EdgeS001G003082P05LogP2 q11EdgeS001G003082P05LogP1_exact hBridge19
theorem q11EdgeS001G003082P05LogP3_exact : (q11EdgeS001G003082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P05LogP3 := by
  have hBridge1 : q11EdgeS001G003082P05LogP3 = N3.frac (44415471782767509423652586384643951231480033378366560191451164357881) (185073295608436028912241810607926521507986105352366094532430120649407902969) := rfl
  have hBridge2 : q11EdgeS001G003082P05LogP2 = N3.frac (1254169359543731373044564748634454685936258321) (32475997977666310427241706745883803978881696795921) := rfl
  have hBridge3 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hInt4 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188186751981 : Int) * (188186751981 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 2387210007533 * 2387210007533 := rfl
  have hBridge8 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P05LogY ^ 2) = (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) := pow_two q11EdgeS001G003082P05LogY
  have hBridge10 : (q11EdgeS001G003082P05LogY ^ 2) = N3.frac (35414253621158407424361) (5698771620065705916746089) := hBridge9.trans hBridge8
  have hInt11 : (32475997977666310427241706745883803978881696795921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185073295608436028912241810607926521507986105352366094532430120649407902969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1254169359543731373044564748634454685936258321 : Int) * (35414253621158407424361 : Int) * (185073295608436028912241810607926521507986105352366094532430120649407902969 : Int) = (44415471782767509423652586384643951231480033378366560191451164357881 : Int) * 32475997977666310427241706745883803978881696795921 * 5698771620065705916746089 := rfl
  have hBridge15 : (q11EdgeS001G003082P05LogP2 * (q11EdgeS001G003082P05LogY ^ 2)) = N3.frac (44415471782767509423652586384643951231480033378366560191451164357881) (185073295608436028912241810607926521507986105352366094532430120649407902969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185073295608436028912241810607926521507986105352366094532430120649407902969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185073295608436028912241810607926521507986105352366094532430120649407902969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44415471782767509423652586384643951231480033378366560191451164357881 : Int) * 185073295608436028912241810607926521507986105352366094532430120649407902969 = (44415471782767509423652586384643951231480033378366560191451164357881 : Int) * 185073295608436028912241810607926521507986105352366094532430120649407902969 := rfl
  have hBridge19 : (q11EdgeS001G003082P05LogP2 * (q11EdgeS001G003082P05LogY ^ 2)) = q11EdgeS001G003082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P05LogY ^ 2) 2 q11EdgeS001G003082P05LogP2 q11EdgeS001G003082P05LogP3 q11EdgeS001G003082P05LogP2_exact hBridge19
theorem q11EdgeS001G003082P05LogP4_exact : (q11EdgeS001G003082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P05LogP4 := by
  have hBridge1 : q11EdgeS001G003082P05LogP4 = N3.frac (1572940782418333336494627104490667950477256686415635663514879206783012398133947413641739041) (1054690444645386284703755317524150367969628729727427218244471503554859107130317057187413357522238241) := rfl
  have hBridge2 : q11EdgeS001G003082P05LogP3 = N3.frac (44415471782767509423652586384643951231480033378366560191451164357881) (185073295608436028912241810607926521507986105352366094532430120649407902969) := rfl
  have hBridge3 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hInt4 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188186751981 : Int) * (188186751981 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 2387210007533 * 2387210007533 := rfl
  have hBridge8 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P05LogY ^ 2) = (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) := pow_two q11EdgeS001G003082P05LogY
  have hBridge10 : (q11EdgeS001G003082P05LogY ^ 2) = N3.frac (35414253621158407424361) (5698771620065705916746089) := hBridge9.trans hBridge8
  have hInt11 : (185073295608436028912241810607926521507986105352366094532430120649407902969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1054690444645386284703755317524150367969628729727427218244471503554859107130317057187413357522238241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44415471782767509423652586384643951231480033378366560191451164357881 : Int) * (35414253621158407424361 : Int) * (1054690444645386284703755317524150367969628729727427218244471503554859107130317057187413357522238241 : Int) = (1572940782418333336494627104490667950477256686415635663514879206783012398133947413641739041 : Int) * 185073295608436028912241810607926521507986105352366094532430120649407902969 * 5698771620065705916746089 := rfl
  have hBridge15 : (q11EdgeS001G003082P05LogP3 * (q11EdgeS001G003082P05LogY ^ 2)) = N3.frac (1572940782418333336494627104490667950477256686415635663514879206783012398133947413641739041) (1054690444645386284703755317524150367969628729727427218244471503554859107130317057187413357522238241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1054690444645386284703755317524150367969628729727427218244471503554859107130317057187413357522238241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1054690444645386284703755317524150367969628729727427218244471503554859107130317057187413357522238241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1572940782418333336494627104490667950477256686415635663514879206783012398133947413641739041 : Int) * 1054690444645386284703755317524150367969628729727427218244471503554859107130317057187413357522238241 = (1572940782418333336494627104490667950477256686415635663514879206783012398133947413641739041 : Int) * 1054690444645386284703755317524150367969628729727427218244471503554859107130317057187413357522238241 := rfl
  have hBridge19 : (q11EdgeS001G003082P05LogP3 * (q11EdgeS001G003082P05LogY ^ 2)) = q11EdgeS001G003082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P05LogY ^ 2) 3 q11EdgeS001G003082P05LogP3 q11EdgeS001G003082P05LogP4 q11EdgeS001G003082P05LogP3_exact hBridge19
theorem q11EdgeS001G003082P05LogP5_exact : (q11EdgeS001G003082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P05LogP5 := by
  have hBridge1 : q11EdgeS001G003082P05LogP5 = N3.frac (55704523799626199996755123678913840229835342211836979740052714838768871857249572551182670121944122817689708177801) (6010439973899607725755766251096045421144012480052769906701889791388851550722559260602229153049319307896054618495542962989449) := rfl
  have hBridge2 : q11EdgeS001G003082P05LogP4 = N3.frac (1572940782418333336494627104490667950477256686415635663514879206783012398133947413641739041) (1054690444645386284703755317524150367969628729727427218244471503554859107130317057187413357522238241) := rfl
  have hBridge3 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hInt4 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188186751981 : Int) * (188186751981 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 2387210007533 * 2387210007533 := rfl
  have hBridge8 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P05LogY ^ 2) = (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) := pow_two q11EdgeS001G003082P05LogY
  have hBridge10 : (q11EdgeS001G003082P05LogY ^ 2) = N3.frac (35414253621158407424361) (5698771620065705916746089) := hBridge9.trans hBridge8
  have hInt11 : (1054690444645386284703755317524150367969628729727427218244471503554859107130317057187413357522238241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6010439973899607725755766251096045421144012480052769906701889791388851550722559260602229153049319307896054618495542962989449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1572940782418333336494627104490667950477256686415635663514879206783012398133947413641739041 : Int) * (35414253621158407424361 : Int) * (6010439973899607725755766251096045421144012480052769906701889791388851550722559260602229153049319307896054618495542962989449 : Int) = (55704523799626199996755123678913840229835342211836979740052714838768871857249572551182670121944122817689708177801 : Int) * 1054690444645386284703755317524150367969628729727427218244471503554859107130317057187413357522238241 * 5698771620065705916746089 := rfl
  have hBridge15 : (q11EdgeS001G003082P05LogP4 * (q11EdgeS001G003082P05LogY ^ 2)) = N3.frac (55704523799626199996755123678913840229835342211836979740052714838768871857249572551182670121944122817689708177801) (6010439973899607725755766251096045421144012480052769906701889791388851550722559260602229153049319307896054618495542962989449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6010439973899607725755766251096045421144012480052769906701889791388851550722559260602229153049319307896054618495542962989449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6010439973899607725755766251096045421144012480052769906701889791388851550722559260602229153049319307896054618495542962989449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55704523799626199996755123678913840229835342211836979740052714838768871857249572551182670121944122817689708177801 : Int) * 6010439973899607725755766251096045421144012480052769906701889791388851550722559260602229153049319307896054618495542962989449 = (55704523799626199996755123678913840229835342211836979740052714838768871857249572551182670121944122817689708177801 : Int) * 6010439973899607725755766251096045421144012480052769906701889791388851550722559260602229153049319307896054618495542962989449 := rfl
  have hBridge19 : (q11EdgeS001G003082P05LogP4 * (q11EdgeS001G003082P05LogY ^ 2)) = q11EdgeS001G003082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P05LogY ^ 2) 4 q11EdgeS001G003082P05LogP4 q11EdgeS001G003082P05LogP5 q11EdgeS001G003082P05LogP4_exact hBridge19
theorem q11EdgeS001G003082P05LogP6_exact : (q11EdgeS001G003082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P05LogP6 := by
  have hBridge1 : q11EdgeS001G003082P05LogP6 = N3.frac (1972734133685816841821910138592337153406068484356165589647771612016786041220660652200511646451909213674472348971634052708364175046810161) (34252124747367546705202116730448181382557991809138411786835991445821680856246270863983930688843293026482544234723537228578122007196676998594119014961) := rfl
  have hBridge2 : q11EdgeS001G003082P05LogP5 = N3.frac (55704523799626199996755123678913840229835342211836979740052714838768871857249572551182670121944122817689708177801) (6010439973899607725755766251096045421144012480052769906701889791388851550722559260602229153049319307896054618495542962989449) := rfl
  have hBridge3 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hInt4 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188186751981 : Int) * (188186751981 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 2387210007533 * 2387210007533 := rfl
  have hBridge8 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P05LogY ^ 2) = (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) := pow_two q11EdgeS001G003082P05LogY
  have hBridge10 : (q11EdgeS001G003082P05LogY ^ 2) = N3.frac (35414253621158407424361) (5698771620065705916746089) := hBridge9.trans hBridge8
  have hInt11 : (6010439973899607725755766251096045421144012480052769906701889791388851550722559260602229153049319307896054618495542962989449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34252124747367546705202116730448181382557991809138411786835991445821680856246270863983930688843293026482544234723537228578122007196676998594119014961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55704523799626199996755123678913840229835342211836979740052714838768871857249572551182670121944122817689708177801 : Int) * (35414253621158407424361 : Int) * (34252124747367546705202116730448181382557991809138411786835991445821680856246270863983930688843293026482544234723537228578122007196676998594119014961 : Int) = (1972734133685816841821910138592337153406068484356165589647771612016786041220660652200511646451909213674472348971634052708364175046810161 : Int) * 6010439973899607725755766251096045421144012480052769906701889791388851550722559260602229153049319307896054618495542962989449 * 5698771620065705916746089 := rfl
  have hBridge15 : (q11EdgeS001G003082P05LogP5 * (q11EdgeS001G003082P05LogY ^ 2)) = N3.frac (1972734133685816841821910138592337153406068484356165589647771612016786041220660652200511646451909213674472348971634052708364175046810161) (34252124747367546705202116730448181382557991809138411786835991445821680856246270863983930688843293026482544234723537228578122007196676998594119014961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34252124747367546705202116730448181382557991809138411786835991445821680856246270863983930688843293026482544234723537228578122007196676998594119014961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34252124747367546705202116730448181382557991809138411786835991445821680856246270863983930688843293026482544234723537228578122007196676998594119014961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1972734133685816841821910138592337153406068484356165589647771612016786041220660652200511646451909213674472348971634052708364175046810161 : Int) * 34252124747367546705202116730448181382557991809138411786835991445821680856246270863983930688843293026482544234723537228578122007196676998594119014961 = (1972734133685816841821910138592337153406068484356165589647771612016786041220660652200511646451909213674472348971634052708364175046810161 : Int) * 34252124747367546705202116730448181382557991809138411786835991445821680856246270863983930688843293026482544234723537228578122007196676998594119014961 := rfl
  have hBridge19 : (q11EdgeS001G003082P05LogP5 * (q11EdgeS001G003082P05LogY ^ 2)) = q11EdgeS001G003082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P05LogY ^ 2) 5 q11EdgeS001G003082P05LogP5 q11EdgeS001G003082P05LogP6 q11EdgeS001G003082P05LogP5_exact hBridge19
def q11EdgeS001G003082P05LogPositive : QI := ⟨((935835574943 : Rat) / 1099511627776), ((935835574945 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G003082P05LogPositive_exact : logPos q11EdgeS001G003082P05LogArgument q11EdgeS001G003082P05LogK = q11EdgeS001G003082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082P05LogArgument q11EdgeS001G003082P05LogK q11EdgeS001G003082P05LogDown q11EdgeS001G003082P05LogUp q11EdgeS001G003082P05LogY q11EdgeS001G003082P05LogH0 q11EdgeS001G003082P05LogP6 q11EdgeS001G003082P05LogPositive
    q11EdgeS001G003082P05LogDown_exact q11EdgeS001G003082P05LogUp_exact q11EdgeS001G003082P05LogY_exact q11EdgeS001G003082P05LogH0_exact q11EdgeS001G003082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P05LogDown = N3.frac (1287698379757) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G003082P05LogUp = N3.frac (643849189879) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G003082P05LogY = N3.frac (188186751981) (2387210007533) := rfl
  have hBridge7 : q11EdgeS001G003082P05LogH0 = N3.frac (2318830730336839158473828785616215570656686646413252743904319293065951322388345993136547621688239080364873217299135583058758508) (2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865) := rfl
  have hBridge8 : q11EdgeS001G003082P05LogP6 = N3.frac (1972734133685816841821910138592337153406068484356165589647771612016786041220660652200511646451909213674472348971634052708364175046810161) (34252124747367546705202116730448181382557991809138411786835991445821680856246270863983930688843293026482544234723537228578122007196676998594119014961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1287698379757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287698379756 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2387210007533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2387210007532 rfl
  have hInt15 : (0 : Int) * 2387210007533 ≤ (188186751981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188186751981 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G003082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5524050245317267849719059583902913437336547653144078261567903603893385701939058478276685251128471235645379213496893954754912559683464937045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188186751981 : Int) * (2318830730336839158473828785616215570656686646413252743904319293065951322388345993136547621688239080364873217299135583058758508 : Int) * (5524050245317267849719059583902913437336547653144078261567903603893385701939058478276685251128471235645379213496893954754912559683464937045 : Int) = (436373223535819843303203172158217179847000271227805437348589844398835434582114639975202615549240064321255923128381946654770412694769604348 : Int) * 2387210007533 * 2314019389951348974415970006671977487140444804820316414080227569684707847028185315331858223923987933539981028120784040750937865 := rfl
  have hBridge21 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogH0) = N3.frac (436373223535819843303203172158217179847000271227805437348589844398835434582114639975202615549240064321255923128381946654770412694769604348) (5524050245317267849719059583902913437336547653144078261567903603893385701939058478276685251128471235645379213496893954754912559683464937045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5524050245317267849719059583902913437336547653144078261567903603893385701939058478276685251128471235645379213496893954754912559683464937045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5524050245317267849719059583902913437336547653144078261567903603893385701939058478276685251128471235645379213496893954754912559683464937045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (436373223535819843303203172158217179847000271227805437348589844398835434582114639975202615549240064321255923128381946654770412694769604348 : Int) * (5524050245317267849719059583902913437336547653144078261567903603893385701939058478276685251128471235645379213496893954754912559683464937045 : Int) = (872746447071639686606406344316434359694000542455610874697179688797670869164229279950405231098480128642511846256763893309540825389539208696 : Int) * 1 * 5524050245317267849719059583902913437336547653144078261567903603893385701939058478276685251128471235645379213496893954754912559683464937045 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogH0)) = N3.frac (872746447071639686606406344316434359694000542455610874697179688797670869164229279950405231098480128642511846256763893309540825389539208696) (5524050245317267849719059583902913437336547653144078261567903603893385701939058478276685251128471235645379213496893954754912559683464937045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34252124747367546705202116730448181382557991809138411786835991445821680856246270863983930688843293026482544234723537228578122007196676998594119014961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81767014976184536892045274410380748408722413981502660299892403129615498318214382159314237598104547424805920791067381027606384579678972378026434684114547349701213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188186751981 : Int) * (1972734133685816841821910138592337153406068484356165589647771612016786041220660652200511646451909213674472348971634052708364175046810161 : Int) * (81767014976184536892045274410380748408722413981502660299892403129615498318214382159314237598104547424805920791067381027606384579678972378026434684114547349701213 : Int) = (371242429140385711389332511422945488355159359245834312287211817499935473947935308648623387092147397837686661606967377881322810333759732833297678941 : Int) * 2387210007533 * 34252124747367546705202116730448181382557991809138411786835991445821680856246270863983930688843293026482544234723537228578122007196676998594119014961 := rfl
  have hBridge31 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogP6) = N3.frac (371242429140385711389332511422945488355159359245834312287211817499935473947935308648623387092147397837686661606967377881322810333759732833297678941) (81767014976184536892045274410380748408722413981502660299892403129615498318214382159314237598104547424805920791067381027606384579678972378026434684114547349701213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2387210007533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (188186751981 : Int) * (188186751981 : Int) * (5698771620065705916746089 : Int) = (35414253621158407424361 : Int) * 2387210007533 * 2387210007533 := rfl
  have hBridge36 : (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) = N3.frac (35414253621158407424361) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G003082P05LogY ^ 2) = (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogY) := pow_two q11EdgeS001G003082P05LogY
  have hBridge38 : (q11EdgeS001G003082P05LogY ^ 2) = N3.frac (35414253621158407424361) (5698771620065705916746089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5698771620065705916746089 - (35414253621158407424361 : Int) * 1) * (5698771620065705916746089 : Int) = (5663357366444547509321728 : Int) * 1 * 5698771620065705916746089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G003082P05LogY ^ 2)) = N3.frac (5663357366444547509321728) (5698771620065705916746089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81767014976184536892045274410380748408722413981502660299892403129615498318214382159314237598104547424805920791067381027606384579678972378026434684114547349701213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5698771620065705916746089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81258884803707425095130621038164384630652848936789701480944078953037278405600761356102993544100435927211903511377369161569466805175713147563671942140359423819776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5663357366444547509321728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (371242429140385711389332511422945488355159359245834312287211817499935473947935308648623387092147397837686661606967377881322810333759732833297678941 : Int) * 5698771620065705916746089 * (81258884803707425095130621038164384630652848936789701480944078953037278405600761356102993544100435927211903511377369161569466805175713147563671942140359423819776 : Int) = (371242429140385711389332511422945488355159359245834312287211817499935473947935308648623387092147397837686661606967377881322810333759732833297678941 : Int) * 81767014976184536892045274410380748408722413981502660299892403129615498318214382159314237598104547424805920791067381027606384579678972378026434684114547349701213 * (5663357366444547509321728 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogP6) / ((1 : Rat) - (q11EdgeS001G003082P05LogY ^ 2))) = N3.frac (371242429140385711389332511422945488355159359245834312287211817499935473947935308648623387092147397837686661606967377881322810333759732833297678941) (81258884803707425095130621038164384630652848936789701480944078953037278405600761356102993544100435927211903511377369161569466805175713147563671942140359423819776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81258884803707425095130621038164384630652848936789701480944078953037278405600761356102993544100435927211903511377369161569466805175713147563671942140359423819776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40629442401853712547565310519082192315326424468394850740472039476518639202800380678051496772050217963605951755688684580784733402587856573781835971070179711909888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (371242429140385711389332511422945488355159359245834312287211817499935473947935308648623387092147397837686661606967377881322810333759732833297678941 : Int) * (40629442401853712547565310519082192315326424468394850740472039476518639202800380678051496772050217963605951755688684580784733402587856573781835971070179711909888 : Int) = (371242429140385711389332511422945488355159359245834312287211817499935473947935308648623387092147397837686661606967377881322810333759732833297678941 : Int) * 1 * 81258884803707425095130621038164384630652848936789701480944078953037278405600761356102993544100435927211903511377369161569466805175713147563671942140359423819776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogP6) / ((1 : Rat) - (q11EdgeS001G003082P05LogY ^ 2)))) = N3.frac (371242429140385711389332511422945488355159359245834312287211817499935473947935308648623387092147397837686661606967377881322810333759732833297678941) (40629442401853712547565310519082192315326424468394850740472039476518639202800380678051496772050217963605951755688684580784733402587856573781835971070179711909888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G003082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G003082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G003082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G003082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((643849189879 : Int) * 1099511627776 - (1287698379757 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G003082P05LogUp - q11EdgeS001G003082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1287698379757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1287698379757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1287698379757 : Int) = (1 : Int) * 1099511627776 * (1287698379757 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G003082P05LogUp - q11EdgeS001G003082P05LogDown) / q11EdgeS001G003082P05LogDown) = N3.frac (1) (1287698379757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5524050245317267849719059583902913437336547653144078261567903603893385701939058478276685251128471235645379213496893954754912559683464937045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40629442401853712547565310519082192315326424468394850740472039476518639202800380678051496772050217963605951755688684580784733402587856573781835971070179711909888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((872746447071639686606406344316434359694000542455610874697179688797670869164229279950405231098480128642511846256763893309540825389539208696 : Int) * 40629442401853712547565310519082192315326424468394850740472039476518639202800380678051496772050217963605951755688684580784733402587856573781835971070179711909888 - (371242429140385711389332511422945488355159359245834312287211817499935473947935308648623387092147397837686661606967377881322810333759732833297678941 : Int) * 5524050245317267849719059583902913437336547653144078261567903603893385701939058478276685251128471235645379213496893954754912559683464937045) * (15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880 : Int) = (2471337510030595575742484776012862038347444456403080919804139140750258491450179611405691880870067857374709370404524155676161100555496176038880710148140984793281059 : Int) * 5524050245317267849719059583902913437336547653144078261567903603893385701939058478276685251128471235645379213496893954754912559683464937045 * 40629442401853712547565310519082192315326424468394850740472039476518639202800380678051496772050217963605951755688684580784733402587856573781835971070179711909888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogP6) / ((1 : Rat) - (q11EdgeS001G003082P05LogY ^ 2))))) = N3.frac (2471337510030595575742484776012862038347444456403080919804139140750258491450179611405691880870067857374709370404524155676161100555496176038880710148140984793281059) (15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G003082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1491769344779365475732101874336876300945346204789354089267896194311111077602209716896994233821805373762921469301237446174823986053116300669289288412286681088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2471337510030595575742484776012862038347444456403080919804139140750258491450179611405691880870067857374709370404524155676161100555496176038880710148140984793281059 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880) * (1491769344779365475732101874336876300945346204789354089267896194311111077602209716896994233821805373762921469301237446174823986053116300669289288412286681088000000000000000000000 : Int) = (1269700826428329372856218985930045751822284914538224503934533521711591261593578114658385969033564204243118319618621791975912540840576642249492029659726575221406249187313269627571 : Int) * 15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogP6) / ((1 : Rat) - (q11EdgeS001G003082P05LogY ^ 2))))) + ((q11EdgeS001G003082P05LogK : Rat) * L2.lo)) = N3.frac (1269700826428329372856218985930045751822284914538224503934533521711591261593578114658385969033564204243118319618621791975912540840576642249492029659726575221406249187313269627571) (1491769344779365475732101874336876300945346204789354089267896194311111077602209716896994233821805373762921469301237446174823986053116300669289288412286681088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5524050245317267849719059583902913437336547653144078261567903603893385701939058478276685251128471235645379213496893954754912559683464937045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40629442401853712547565310519082192315326424468394850740472039476518639202800380678051496772050217963605951755688684580784733402587856573781835971070179711909888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((872746447071639686606406344316434359694000542455610874697179688797670869164229279950405231098480128642511846256763893309540825389539208696 : Int) * 40629442401853712547565310519082192315326424468394850740472039476518639202800380678051496772050217963605951755688684580784733402587856573781835971070179711909888 + (371242429140385711389332511422945488355159359245834312287211817499935473947935308648623387092147397837686661606967377881322810333759732833297678941 : Int) * 5524050245317267849719059583902913437336547653144078261567903603893385701939058478276685251128471235645379213496893954754912559683464937045) * (15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880 : Int) = (2471337510030881432412922873010631824381240124429114392510758433170719644549654561720631791057727297382770323900859174405598465436464794602837705142422624006065629 : Int) * 5524050245317267849719059583902913437336547653144078261567903603893385701939058478276685251128471235645379213496893954754912559683464937045 * 40629442401853712547565310519082192315326424468394850740472039476518639202800380678051496772050217963605951755688684580784733402587856573781835971070179711909888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogP6) / ((1 : Rat) - (q11EdgeS001G003082P05LogY ^ 2))))) = N3.frac (2471337510030881432412922873010631824381240124429114392510758433170719644549654561720631791057727297382770323900859174405598465436464794602837705142422624006065629) (15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1287698379757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2471337510030881432412922873010631824381240124429114392510758433170719644549654561720631791057727297382770323900859174405598465436464794602837705142422624006065629 : Int) * 1287698379757 + (1 : Int) * 15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880) * (15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880 : Int) = (2471337510043028947367213275600643013476018175630383854278847709437982968536599908209229428151733000854326077399264864351447994439090050610097931710906962632789469 : Int) * 15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880 * 1287698379757 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogP6) / ((1 : Rat) - (q11EdgeS001G003082P05LogY ^ 2))))) + ((q11EdgeS001G003082P05LogUp - q11EdgeS001G003082P05LogDown) / q11EdgeS001G003082P05LogDown)) = N3.frac (2471337510043028947367213275600643013476018175630383854278847709437982968536599908209229428151733000854326077399264864351447994439090050610097931710906962632789469) (15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G003082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1491769344779365475732101874336876300945346204789354089267896194311111077602209716896994233821805373762921469301237446174823986053116300669289288412286681088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2471337510043028947367213275600643013476018175630383854278847709437982968536599908209229428151733000854326077399264864351447994439090050610097931710906962632789469 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880) * (1491769344779365475732101874336876300945346204789354089267896194311111077602209716896994233821805373762921469301237446174823986053116300669289288412286681088000000000000000000000 : Int) = (1269700826429515111576194537050088042935126173901127105035084100983676117113969772678595970347226093323229492604841202165662753062631506955037392506364520646479340393755341464909 : Int) * 15642335324713679330812644549846644041400673420332017535081735198459676093078146561049826257239333915988291425940143563602122359996324780906006848862019189085306880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogP6) / ((1 : Rat) - (q11EdgeS001G003082P05LogY ^ 2))))) + ((q11EdgeS001G003082P05LogUp - q11EdgeS001G003082P05LogDown) / q11EdgeS001G003082P05LogDown)) + ((q11EdgeS001G003082P05LogK : Rat) * L2.hi)) = N3.frac (1269700826429515111576194537050088042935126173901127105035084100983676117113969772678595970347226093323229492604841202165662753062631506955037392506364520646479340393755341464909) (1491769344779365475732101874336876300945346204789354089267896194311111077602209716896994233821805373762921469301237446174823986053116300669289288412286681088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1491769344779365475732101874336876300945346204789354089267896194311111077602209716896994233821805373762921469301237446174823986053116300669289288412286681088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935835574943 : Int) * 1491769344779365475732101874336876300945346204789354089267896194311111077602209716896994233821805373762921469301237446174823986053116300669289288412286681088000000000000000000000 ≤ (1269700826428329372856218985930045751822284914538224503934533521711591261593578114658385969033564204243118319618621791975912540840576642249492029659726575221406249187313269627571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 804983484938296212762075890415044676344067358359288041169264520932284336691262263788299620686529051154812114764232082789396656533798915800384291444327865737490216255371499012096 rfl
  have hInt114 : (1269700826428329372856218985930045751822284914538224503934533521711591261593578114658385969033564204243118319618621791975912540840576642249492029659726575221406249187313269627571 : Int) * 1099511627776 < ((935835574943 : Int)+1) * 1491769344779365475732101874336876300945346204789354089267896194311111077602209716896994233821805373762921469301237446174823986053116300669289288412286681088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686785859841069262970025983921831624601278846430066048098631673378826740910947453108694613135276322608109354537005363385427329519317384868904996967958815350509783744628500987903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogP6) / ((1 : Rat) - (q11EdgeS001G003082P05LogY ^ 2))))) + ((q11EdgeS001G003082P05LogK : Rat) * L2.lo))) = N3.frac (935835574943) 1099511627776 := root129_rdn_cert (935835574943 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1491769344779365475732101874336876300945346204789354089267896194311111077602209716896994233821805373762921469301237446174823986053116300669289288412286681088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935835574945 : Int)-1) * 1491769344779365475732101874336876300945346204789354089267896194311111077602209716896994233821805373762921469301237446174823986053116300669289288412286681088000000000000000000000 < (1269700826429515111576194537050088042935126173901127105035084100983676117113969772678595970347226093323229492604841202165662753062631506955037392506364520646479340393755341464909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616947650276279595950373495518719953797560797780710417171113017044784729941676596630787396632918754514713159481891507727566930454315452446535426282407940820724279576802973712383 rfl
  have hInt118 : (1269700826429515111576194537050088042935126173901127105035084100983676117113969772678595970347226093323229492604841202165662753062631506955037392506364520646479340393755341464909 : Int) * 1099511627776 ≤ (935835574945 : Int) * 1491769344779365475732101874336876300945346204789354089267896194311111077602209716896994233821805373762921469301237446174823986053116300669289288412286681088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 874821694503085879781728378818156347147785407008643672096783177266326347660533120266206837188886619248208309819345938447257055598800848222753862129878740267275720423197026287616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogP6) / ((1 : Rat) - (q11EdgeS001G003082P05LogY ^ 2))))) + ((q11EdgeS001G003082P05LogUp - q11EdgeS001G003082P05LogDown) / q11EdgeS001G003082P05LogDown)) + ((q11EdgeS001G003082P05LogK : Rat) * L2.hi))) = N3.frac (935835574945) 1099511627776 := root129_rup_cert (935835574945 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G003082P05LogPositive.lo = N3.frac (935835574943) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G003082P05LogPositive.hi = N3.frac (935835574945) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935835574943 : Int) * 1099511627776 = (935835574943 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogP6) / ((1 : Rat) - (q11EdgeS001G003082P05LogY ^ 2))))) + ((q11EdgeS001G003082P05LogK : Rat) * L2.lo))) = q11EdgeS001G003082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935835574945 : Int) * 1099511627776 = (935835574945 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P05LogY * q11EdgeS001G003082P05LogP6) / ((1 : Rat) - (q11EdgeS001G003082P05LogY ^ 2))))) + ((q11EdgeS001G003082P05LogUp - q11EdgeS001G003082P05LogDown) / q11EdgeS001G003082P05LogDown)) + ((q11EdgeS001G003082P05LogK : Rat) * L2.hi))) = q11EdgeS001G003082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G003082P05LogValue : QI := ⟨((935835574943 : Rat) / 1099511627776), ((935835574945 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G003082P05LogValue_exact : logI q11EdgeS001G003082P05LogArgument = q11EdgeS001G003082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082P05LogArgument q11EdgeS001G003082P05LogK q11EdgeS001G003082P05LogPositive q11EdgeS001G003082P05LogValue q11EdgeS001G003082P05LogK_exact q11EdgeS001G003082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P05LogArgument = N3.frac (57312774101045807346617522614241127070649) (24468486772532885033823204042979506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24468486772532885033823204042979506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24468486772532885033823204042979506249999 rfl
  have hInt7 : (0 : Int) * 24468486772532885033823204042979506250000 < (57312774101045807346617522614241127070649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57312774101045807346617522614241127070648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P05LogPositive.lo = N3.frac (935835574943) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G003082P05LogPositive.hi = N3.frac (935835574945) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G003082P05LogValue.lo = N3.frac (935835574943) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G003082P05LogValue.hi = N3.frac (935835574945) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (935835574943 : Int) * 1099511627776 = (935835574943 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G003082P05LogPositive.lo = q11EdgeS001G003082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (935835574945 : Int) * 1099511627776 = (935835574945 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G003082P05LogPositive.hi = q11EdgeS001G003082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082P05AtanMagnitude : Rat := ((239102802948549667093 : Rat) / 11942517456250000000)
def q11EdgeS001G003082P05AtanReduced : Rat := ((11942517456250000000 : Rat) / 239102802948549667093)
def q11EdgeS001G003082P05AtanRatio : Rat := ((11942517456250000000 : Rat) / 239102802948549667093)
def q11EdgeS001G003082P05AtanDown : Rat := ((54917536081 : Rat) / 1099511627776)
def q11EdgeS001G003082P05AtanUp : Rat := ((27458768041 : Rat) / 549755813888)
def q11EdgeS001G003082P05AtanIndex : Nat := 0
theorem q11EdgeS001G003082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082P05AtanArgument = q11EdgeS001G003082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082P05AtanArgument = N3.frac (239102802948549667093) (11942517456250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11942517456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11942517456249999999 rfl
  have hInt5 : (0 : Int) * 11942517456250000000 ≤ (239102802948549667093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239102802948549667093 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082P05AtanMagnitude = N3.frac (239102802948549667093) (11942517456250000000) := rfl
  have hInt8 : (11942517456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11942517456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (239102802948549667093 : Int) * 11942517456250000000 = (239102802948549667093 : Int) * 11942517456250000000 := rfl
  have hBridge11 : q11EdgeS001G003082P05AtanArgument = q11EdgeS001G003082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082P05AtanMagnitude = q11EdgeS001G003082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G003082P05AtanMagnitude = N3.frac (239102802948549667093) (11942517456250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11942517456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11942517456249999999 rfl
  have hInt5 : (1 : Int) * 11942517456250000000 < (239102802948549667093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227160285492299667092 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11942517456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (239102802948549667093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (239102802948549667093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11942517456250000000 * (239102802948549667093 : Int) = (11942517456250000000 : Int) * 1 * (239102802948549667093 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082P05AtanMagnitude) = N3.frac (11942517456250000000) (239102802948549667093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082P05AtanReduced = N3.frac (11942517456250000000) (239102802948549667093) := rfl
  have hInt14 : (239102802948549667093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (239102802948549667093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11942517456250000000 : Int) * 239102802948549667093 = (11942517456250000000 : Int) * 239102802948549667093 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082P05AtanMagnitude) = q11EdgeS001G003082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082P05AtanIndex_exact : atIdx q11EdgeS001G003082P05AtanReduced = q11EdgeS001G003082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G003082P05AtanReduced = N3.frac (11942517456250000000) (239102802948549667093) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (239102802948549667093 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239102802948549667092 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11942517456250000000 : Int) * 8 < (1 : Int) * 239102802948549667093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143562663298549667092 rfl
  have hBridge13 : q11EdgeS001G003082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G003082P05AtanIndex]
theorem q11EdgeS001G003082P05AtanRatio_exact : (q11EdgeS001G003082P05AtanReduced - (q11EdgeS001G003082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082P05AtanReduced * ((q11EdgeS001G003082P05AtanIndex : Rat) / 4)) = q11EdgeS001G003082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G003082P05AtanReduced = N3.frac (11942517456250000000) (239102802948549667093) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G003082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G003082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G003082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (239102802948549667093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239102802948549667093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11942517456250000000 : Int) * 1 - (0 : Int) * 239102802948549667093) * (239102802948549667093 : Int) = (11942517456250000000 : Int) * 239102802948549667093 * 1 := rfl
  have hBridge16 : (q11EdgeS001G003082P05AtanReduced - ((q11EdgeS001G003082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (11942517456250000000) (239102802948549667093) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (239102802948549667093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11942517456250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 239102802948549667093 * 1 := rfl
  have hBridge22 : (q11EdgeS001G003082P05AtanReduced * ((q11EdgeS001G003082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082P05AtanReduced * ((q11EdgeS001G003082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239102802948549667093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239102802948549667093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11942517456250000000 : Int) * 1 * (239102802948549667093 : Int) = (11942517456250000000 : Int) * 239102802948549667093 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P05AtanReduced - ((q11EdgeS001G003082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P05AtanReduced * ((q11EdgeS001G003082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11942517456250000000) (239102802948549667093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082P05AtanRatio = N3.frac (11942517456250000000) (239102802948549667093) := rfl
  have hInt35 : (239102802948549667093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (239102802948549667093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11942517456250000000 : Int) * 239102802948549667093 = (11942517456250000000 : Int) * 239102802948549667093 := rfl
  have hBridge38 : ((q11EdgeS001G003082P05AtanReduced - ((q11EdgeS001G003082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P05AtanReduced * ((q11EdgeS001G003082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082P05AtanDown_exact : rdn q11EdgeS001G003082P05AtanRatio = q11EdgeS001G003082P05AtanDown := by
  have hBridge1 : q11EdgeS001G003082P05AtanRatio = N3.frac (11942517456250000000) (239102802948549667093) := rfl
  have hInt2 : 0 < (239102802948549667093 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54917536081 : Int) * 239102802948549667093 ≤ (11942517456250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69522835599634117467 rfl
  have hInt4 : (11942517456250000000 : Int) * 1099511627776 < ((54917536081 : Int)+1) * 239102802948549667093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169579967348915549625 rfl
  have hBridge5 : (rdn q11EdgeS001G003082P05AtanRatio) = N3.frac (54917536081) 1099511627776 := root129_rdn_cert (54917536081 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54917536081 : Int) * 1099511627776 = (54917536081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082P05AtanRatio) = q11EdgeS001G003082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082P05AtanUp_exact : rup q11EdgeS001G003082P05AtanRatio = q11EdgeS001G003082P05AtanUp := by
  have hBridge1 : q11EdgeS001G003082P05AtanRatio = N3.frac (11942517456250000000) (239102802948549667093) := rfl
  have hInt2 : 0 < (239102802948549667093 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54917536082 : Int)-1) * 239102802948549667093 < (11942517456250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69522835599634117466 rfl
  have hInt4 : (11942517456250000000 : Int) * 1099511627776 ≤ (54917536082 : Int) * 239102802948549667093 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169579967348915549626 rfl
  have hBridge5 : (rup q11EdgeS001G003082P05AtanRatio) = N3.frac (54917536082) 1099511627776 := root129_rup_cert (54917536082 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P05AtanUp = N3.frac (27458768041) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54917536082 : Int) * 549755813888 = (27458768041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082P05AtanRatio) = q11EdgeS001G003082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082P05AtanH0 : Rat := ((8940066435314330763524344244310025667255873401568131814206872843273501866368040456543253597268168181750148367250952249696613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G003082P05AtanH1 : Rat := ((2463378806889727376064973698212852332540896886534710875182538222638952178728311363413894955948933307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G003082P05AtanH2 : Rat := ((1222247382241786345110175729166508977755620083574646775863124736621788057893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G003082P05AtanH3 : Rat := ((144408489853608421913431071056734978902438877189375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G003082P05AtanH4 : Rat := ((13271040593838049490220887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G003082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P05AtanP1 : Rat := ((3015935769207936838561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G003082P05AtanP2 : Rat := ((9095868563987869659261034505648743376550721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G003082P05AtanP3 : Rat := ((27432555354145047540637216625229349509800088500701794305605152481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G003082P05AtanP4 : Rat := ((82734824933342750126003817605265814015677403437250468538709038095874640577851485619841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G003082P05AtanP5 : Rat := ((249522917875625058777381259565303709472238854983917398439488966247187130692654608628598212110295891035488801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G003082P05AtanP6 : Rat := ((752545093258232114691005057797231311754286669731063778995101877716396493594336908140880713695827814986968955155011050935260455361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G003082P05AtanH6_exact : hsum (-q11EdgeS001G003082P05AtanDown ^ 2) 6 0 = q11EdgeS001G003082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54917536081 : Int) * (54917536081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3015935769207936838561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05AtanDown ^ 2) = (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) := pow_two q11EdgeS001G003082P05AtanDown
  have hBridge8 : (q11EdgeS001G003082P05AtanDown ^ 2) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P05AtanDown ^ 2)) = N3.frac (-3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082P05AtanH5_exact : hsum (-q11EdgeS001G003082P05AtanDown ^ 2) 5 1 = q11EdgeS001G003082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54917536081 : Int) * (54917536081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3015935769207936838561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05AtanDown ^ 2) = (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) := pow_two q11EdgeS001G003082P05AtanDown
  have hBridge8 : (q11EdgeS001G003082P05AtanDown ^ 2) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P05AtanDown ^ 2)) = N3.frac (-3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3015935769207936838561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH6)) = q11EdgeS001G003082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P05AtanDown ^ 2) 5 0 q11EdgeS001G003082P05AtanH6 q11EdgeS001G003082P05AtanH5 q11EdgeS001G003082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2c16d752237f08ef : q11EdgeS001G003082P05AtanH4 = N3.frac (13271040593838049490220887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P05AtanH4_exact : hsum (-q11EdgeS001G003082P05AtanDown ^ 2) 4 2 = q11EdgeS001G003082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54917536081 : Int) * (54917536081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3015935769207936838561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05AtanDown ^ 2) = (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) := pow_two q11EdgeS001G003082P05AtanDown
  have hBridge8 : (q11EdgeS001G003082P05AtanDown ^ 2) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P05AtanDown ^ 2)) = N3.frac (-3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P05AtanH4 = N3.frac (13271040593838049490220887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c16d752237f08ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3015935769207936838561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3015935769207936838561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH5) = N3.frac (-3015935769207936838561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3015935769207936838561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13271040593838049490220887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH5)) = N3.frac (13271040593838049490220887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13271040593838049490220887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13271040593838049490220887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH5)) = q11EdgeS001G003082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P05AtanDown ^ 2) 4 1 q11EdgeS001G003082P05AtanH5 q11EdgeS001G003082P05AtanH4 q11EdgeS001G003082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e3cfb06a08b96df1 : q11EdgeS001G003082P05AtanH3 = N3.frac (144408489853608421913431071056734978902438877189375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P05AtanH3_exact : hsum (-q11EdgeS001G003082P05AtanDown ^ 2) 3 3 = q11EdgeS001G003082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54917536081 : Int) * (54917536081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3015935769207936838561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05AtanDown ^ 2) = (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) := pow_two q11EdgeS001G003082P05AtanDown
  have hBridge8 : (q11EdgeS001G003082P05AtanDown ^ 2) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P05AtanDown ^ 2)) = N3.frac (-3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P05AtanH3 = N3.frac (144408489853608421913431071056734978902438877189375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e3cfb06a08b96df1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P05AtanH4 = N3.frac (13271040593838049490220887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c16d752237f08ef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3015935769207936838561 : Int) * (13271040593838049490220887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-40024606021566712676246768882434291928349223607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH4) = N3.frac (-40024606021566712676246768882434291928349223607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-40024606021566712676246768882434291928349223607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144408489853608421913431071056734978902438877189375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH4)) = N3.frac (144408489853608421913431071056734978902438877189375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144408489853608421913431071056734978902438877189375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144408489853608421913431071056734978902438877189375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH4)) = q11EdgeS001G003082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P05AtanDown ^ 2) 3 2 q11EdgeS001G003082P05AtanH4 q11EdgeS001G003082P05AtanH3 q11EdgeS001G003082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0d38a404bd540802 : q11EdgeS001G003082P05AtanH2 = N3.frac (1222247382241786345110175729166508977755620083574646775863124736621788057893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P05AtanH2_exact : hsum (-q11EdgeS001G003082P05AtanDown ^ 2) 2 4 = q11EdgeS001G003082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54917536081 : Int) * (54917536081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3015935769207936838561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05AtanDown ^ 2) = (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) := pow_two q11EdgeS001G003082P05AtanDown
  have hBridge8 : (q11EdgeS001G003082P05AtanDown ^ 2) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P05AtanDown ^ 2)) = N3.frac (-3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P05AtanH2 = N3.frac (1222247382241786345110175729166508977755620083574646775863124736621788057893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d38a404bd540802
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P05AtanH3 = N3.frac (144408489853608421913431071056734978902438877189375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e3cfb06a08b96df1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3015935769207936838561 : Int) * (144408489853608421913431071056734978902438877189375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-435526729926799058209887769666710742565251392031432423029672174799489375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH3) = N3.frac (-435526729926799058209887769666710742565251392031432423029672174799489375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-435526729926799058209887769666710742565251392031432423029672174799489375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222247382241786345110175729166508977755620083574646775863124736621788057893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH3)) = N3.frac (1222247382241786345110175729166508977755620083574646775863124736621788057893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222247382241786345110175729166508977755620083574646775863124736621788057893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222247382241786345110175729166508977755620083574646775863124736621788057893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH3)) = q11EdgeS001G003082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P05AtanDown ^ 2) 2 3 q11EdgeS001G003082P05AtanH3 q11EdgeS001G003082P05AtanH2 q11EdgeS001G003082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8ec2bb7008b3ad5e : q11EdgeS001G003082P05AtanH1 = N3.frac (2463378806889727376064973698212852332540896886534710875182538222638952178728311363413894955948933307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P05AtanH1_exact : hsum (-q11EdgeS001G003082P05AtanDown ^ 2) 1 5 = q11EdgeS001G003082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54917536081 : Int) * (54917536081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3015935769207936838561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05AtanDown ^ 2) = (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) := pow_two q11EdgeS001G003082P05AtanDown
  have hBridge8 : (q11EdgeS001G003082P05AtanDown ^ 2) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P05AtanDown ^ 2)) = N3.frac (-3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P05AtanH1 = N3.frac (2463378806889727376064973698212852332540896886534710875182538222638952178728311363413894955948933307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ec2bb7008b3ad5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P05AtanH2 = N3.frac (1222247382241786345110175729166508977755620083574646775863124736621788057893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d38a404bd540802
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3015935769207936838561 : Int) * (1222247382241786345110175729166508977755620083574646775863124736621788057893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3686219598923769101276372412980359825226836787223074106294834395711604548328471862626254462811973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH2) = N3.frac (-3686219598923769101276372412980359825226836787223074106294834395711604548328471862626254462811973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3686219598923769101276372412980359825226836787223074106294834395711604548328471862626254462811973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463378806889727376064973698212852332540896886534710875182538222638952178728311363413894955948933307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH2)) = N3.frac (2463378806889727376064973698212852332540896886534710875182538222638952178728311363413894955948933307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463378806889727376064973698212852332540896886534710875182538222638952178728311363413894955948933307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463378806889727376064973698212852332540896886534710875182538222638952178728311363413894955948933307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH2)) = q11EdgeS001G003082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P05AtanDown ^ 2) 1 4 q11EdgeS001G003082P05AtanH2 q11EdgeS001G003082P05AtanH1 q11EdgeS001G003082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1e0f7f13a3ea19e1 : q11EdgeS001G003082P05AtanH0 = N3.frac (8940066435314330763524344244310025667255873401568131814206872843273501866368040456543253597268168181750148367250952249696613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P05AtanH0_exact : hsum (-q11EdgeS001G003082P05AtanDown ^ 2) 0 6 = q11EdgeS001G003082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54917536081 : Int) * (54917536081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3015935769207936838561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P05AtanDown ^ 2) = (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) := pow_two q11EdgeS001G003082P05AtanDown
  have hBridge8 : (q11EdgeS001G003082P05AtanDown ^ 2) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P05AtanDown ^ 2)) = N3.frac (-3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P05AtanH0 = N3.frac (8940066435314330763524344244310025667255873401568131814206872843273501866368040456543253597268168181750148367250952249696613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e0f7f13a3ea19e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P05AtanH1 = N3.frac (2463378806889727376064973698212852332540896886534710875182538222638952178728311363413894955948933307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ec2bb7008b3ad5e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3015935769207936838561 : Int) * (2463378806889727376064973698212852332540896886534710875182538222638952178728311363413894955948933307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7429392256807499633415686680410477296557170585127657751361827139842143920314282848467551847509404175256123634617814851227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH1) = N3.frac (-7429392256807499633415686680410477296557170585127657751361827139842143920314282848467551847509404175256123634617814851227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7429392256807499633415686680410477296557170585127657751361827139842143920314282848467551847509404175256123634617814851227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940066435314330763524344244310025667255873401568131814206872843273501866368040456543253597268168181750148367250952249696613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH1)) = N3.frac (8940066435314330763524344244310025667255873401568131814206872843273501866368040456543253597268168181750148367250952249696613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940066435314330763524344244310025667255873401568131814206872843273501866368040456543253597268168181750148367250952249696613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940066435314330763524344244310025667255873401568131814206872843273501866368040456543253597268168181750148367250952249696613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P05AtanDown ^ 2)) * q11EdgeS001G003082P05AtanH1)) = q11EdgeS001G003082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P05AtanDown ^ 2) 0 5 q11EdgeS001G003082P05AtanH1 q11EdgeS001G003082P05AtanH0 q11EdgeS001G003082P05AtanH1_exact hBridge33
theorem q11EdgeS001G003082P05AtanP0_exact : (q11EdgeS001G003082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G003082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e08aee6f835a7984 : q11EdgeS001G003082P05AtanP1 = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P05AtanP1_exact : (q11EdgeS001G003082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G003082P05AtanP1 = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e08aee6f835a7984
  have hBridge2 : q11EdgeS001G003082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54917536081 : Int) * (54917536081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3015935769207936838561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P05AtanDown ^ 2) = (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) := pow_two q11EdgeS001G003082P05AtanDown
  have hBridge10 : (q11EdgeS001G003082P05AtanDown ^ 2) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3015935769207936838561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3015935769207936838561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P05AtanP0 * (q11EdgeS001G003082P05AtanDown ^ 2)) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3015935769207936838561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3015935769207936838561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P05AtanP0 * (q11EdgeS001G003082P05AtanDown ^ 2)) = q11EdgeS001G003082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P05AtanDown ^ 2) 0 q11EdgeS001G003082P05AtanP0 q11EdgeS001G003082P05AtanP1 q11EdgeS001G003082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_55bf94af959ddcf8 : q11EdgeS001G003082P05AtanP2 = N3.frac (9095868563987869659261034505648743376550721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P05AtanP2_exact : (q11EdgeS001G003082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G003082P05AtanP2 = N3.frac (9095868563987869659261034505648743376550721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_55bf94af959ddcf8
  have hBridge2 : q11EdgeS001G003082P05AtanP1 = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e08aee6f835a7984
  have hBridge3 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54917536081 : Int) * (54917536081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3015935769207936838561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P05AtanDown ^ 2) = (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) := pow_two q11EdgeS001G003082P05AtanDown
  have hBridge10 : (q11EdgeS001G003082P05AtanDown ^ 2) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3015935769207936838561 : Int) * (3015935769207936838561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9095868563987869659261034505648743376550721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P05AtanP1 * (q11EdgeS001G003082P05AtanDown ^ 2)) = N3.frac (9095868563987869659261034505648743376550721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9095868563987869659261034505648743376550721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9095868563987869659261034505648743376550721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P05AtanP1 * (q11EdgeS001G003082P05AtanDown ^ 2)) = q11EdgeS001G003082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P05AtanDown ^ 2) 1 q11EdgeS001G003082P05AtanP1 q11EdgeS001G003082P05AtanP2 q11EdgeS001G003082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4d22f13777c291ca : q11EdgeS001G003082P05AtanP3 = N3.frac (27432555354145047540637216625229349509800088500701794305605152481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P05AtanP3_exact : (q11EdgeS001G003082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G003082P05AtanP3 = N3.frac (27432555354145047540637216625229349509800088500701794305605152481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d22f13777c291ca
  have hBridge2 : q11EdgeS001G003082P05AtanP2 = N3.frac (9095868563987869659261034505648743376550721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_55bf94af959ddcf8
  have hBridge3 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54917536081 : Int) * (54917536081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3015935769207936838561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P05AtanDown ^ 2) = (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) := pow_two q11EdgeS001G003082P05AtanDown
  have hBridge10 : (q11EdgeS001G003082P05AtanDown ^ 2) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9095868563987869659261034505648743376550721 : Int) * (3015935769207936838561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (27432555354145047540637216625229349509800088500701794305605152481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P05AtanP2 * (q11EdgeS001G003082P05AtanDown ^ 2)) = N3.frac (27432555354145047540637216625229349509800088500701794305605152481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27432555354145047540637216625229349509800088500701794305605152481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (27432555354145047540637216625229349509800088500701794305605152481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P05AtanP2 * (q11EdgeS001G003082P05AtanDown ^ 2)) = q11EdgeS001G003082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P05AtanDown ^ 2) 2 q11EdgeS001G003082P05AtanP2 q11EdgeS001G003082P05AtanP3 q11EdgeS001G003082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f91e2a2097e05f2c : q11EdgeS001G003082P05AtanP4 = N3.frac (82734824933342750126003817605265814015677403437250468538709038095874640577851485619841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P05AtanP4_exact : (q11EdgeS001G003082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G003082P05AtanP4 = N3.frac (82734824933342750126003817605265814015677403437250468538709038095874640577851485619841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f91e2a2097e05f2c
  have hBridge2 : q11EdgeS001G003082P05AtanP3 = N3.frac (27432555354145047540637216625229349509800088500701794305605152481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d22f13777c291ca
  have hBridge3 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54917536081 : Int) * (54917536081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3015935769207936838561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P05AtanDown ^ 2) = (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) := pow_two q11EdgeS001G003082P05AtanDown
  have hBridge10 : (q11EdgeS001G003082P05AtanDown ^ 2) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27432555354145047540637216625229349509800088500701794305605152481 : Int) * (3015935769207936838561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (82734824933342750126003817605265814015677403437250468538709038095874640577851485619841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P05AtanP3 * (q11EdgeS001G003082P05AtanDown ^ 2)) = N3.frac (82734824933342750126003817605265814015677403437250468538709038095874640577851485619841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82734824933342750126003817605265814015677403437250468538709038095874640577851485619841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (82734824933342750126003817605265814015677403437250468538709038095874640577851485619841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P05AtanP3 * (q11EdgeS001G003082P05AtanDown ^ 2)) = q11EdgeS001G003082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P05AtanDown ^ 2) 3 q11EdgeS001G003082P05AtanP3 q11EdgeS001G003082P05AtanP4 q11EdgeS001G003082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f3fed7aeb5d5f351 : q11EdgeS001G003082P05AtanP5 = N3.frac (249522917875625058777381259565303709472238854983917398439488966247187130692654608628598212110295891035488801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P05AtanP5_exact : (q11EdgeS001G003082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G003082P05AtanP5 = N3.frac (249522917875625058777381259565303709472238854983917398439488966247187130692654608628598212110295891035488801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3fed7aeb5d5f351
  have hBridge2 : q11EdgeS001G003082P05AtanP4 = N3.frac (82734824933342750126003817605265814015677403437250468538709038095874640577851485619841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f91e2a2097e05f2c
  have hBridge3 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54917536081 : Int) * (54917536081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3015935769207936838561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P05AtanDown ^ 2) = (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) := pow_two q11EdgeS001G003082P05AtanDown
  have hBridge10 : (q11EdgeS001G003082P05AtanDown ^ 2) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82734824933342750126003817605265814015677403437250468538709038095874640577851485619841 : Int) * (3015935769207936838561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (249522917875625058777381259565303709472238854983917398439488966247187130692654608628598212110295891035488801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P05AtanP4 * (q11EdgeS001G003082P05AtanDown ^ 2)) = N3.frac (249522917875625058777381259565303709472238854983917398439488966247187130692654608628598212110295891035488801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (249522917875625058777381259565303709472238854983917398439488966247187130692654608628598212110295891035488801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (249522917875625058777381259565303709472238854983917398439488966247187130692654608628598212110295891035488801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P05AtanP4 * (q11EdgeS001G003082P05AtanDown ^ 2)) = q11EdgeS001G003082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P05AtanDown ^ 2) 4 q11EdgeS001G003082P05AtanP4 q11EdgeS001G003082P05AtanP5 q11EdgeS001G003082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2471b62e37ae525c : q11EdgeS001G003082P05AtanP6 = N3.frac (752545093258232114691005057797231311754286669731063778995101877716396493594336908140880713695827814986968955155011050935260455361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P05AtanP6_exact : (q11EdgeS001G003082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G003082P05AtanP6 = N3.frac (752545093258232114691005057797231311754286669731063778995101877716396493594336908140880713695827814986968955155011050935260455361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2471b62e37ae525c
  have hBridge2 : q11EdgeS001G003082P05AtanP5 = N3.frac (249522917875625058777381259565303709472238854983917398439488966247187130692654608628598212110295891035488801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3fed7aeb5d5f351
  have hBridge3 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54917536081 : Int) * (54917536081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3015935769207936838561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P05AtanDown ^ 2) = (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanDown) := pow_two q11EdgeS001G003082P05AtanDown
  have hBridge10 : (q11EdgeS001G003082P05AtanDown ^ 2) = N3.frac (3015935769207936838561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (249522917875625058777381259565303709472238854983917398439488966247187130692654608628598212110295891035488801 : Int) * (3015935769207936838561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (752545093258232114691005057797231311754286669731063778995101877716396493594336908140880713695827814986968955155011050935260455361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P05AtanP5 * (q11EdgeS001G003082P05AtanDown ^ 2)) = N3.frac (752545093258232114691005057797231311754286669731063778995101877716396493594336908140880713695827814986968955155011050935260455361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (752545093258232114691005057797231311754286669731063778995101877716396493594336908140880713695827814986968955155011050935260455361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (752545093258232114691005057797231311754286669731063778995101877716396493594336908140880713695827814986968955155011050935260455361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P05AtanP5 * (q11EdgeS001G003082P05AtanDown ^ 2)) = q11EdgeS001G003082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P05AtanDown ^ 2) 5 q11EdgeS001G003082P05AtanP5 q11EdgeS001G003082P05AtanP6 q11EdgeS001G003082P05AtanP5_exact hBridge19
def q11EdgeS001G003082P05AtanSeries : QI := ⟨((7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999 : Rat) / (45045 * 2 ^ 520)), ((7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G003082P05AtanShifted : QI := ⟨((7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999 : Rat) / (45045 * 2 ^ 520)), ((7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G003082P05AtanPositive : QI := ⟨((4485102702030253197438061519606379400657635805521142782720240387189282751271188610438563779106092951888785882236932520853574097811621443430374760125212949304140843046770999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4485102702032935300607017275142881349106593276303771409487155731741187552764422857992899845875159641650004246497471210160726794598341292680940866310311160146261843198613749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G003082P05AtanValue : QI := ⟨((1672236889885 : Rat) / 1099511627776), ((1672236889887 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ed1d4d888caa3050 : q11EdgeS001G003082P05AtanSeries.lo = N3.frac (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e624b741f77eed2 : q11EdgeS001G003082P05AtanSeries.hi = N3.frac (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P05AtanSeries_exact : atser q11EdgeS001G003082P05AtanRatio = q11EdgeS001G003082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082P05AtanRatio q11EdgeS001G003082P05AtanDown q11EdgeS001G003082P05AtanUp q11EdgeS001G003082P05AtanH0 q11EdgeS001G003082P05AtanP6 q11EdgeS001G003082P05AtanSeries
    q11EdgeS001G003082P05AtanDown_exact q11EdgeS001G003082P05AtanUp_exact q11EdgeS001G003082P05AtanH0_exact q11EdgeS001G003082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P05AtanDown = N3.frac (54917536081) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G003082P05AtanUp = N3.frac (27458768041) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G003082P05AtanH0 = N3.frac (8940066435314330763524344244310025667255873401568131814206872843273501866368040456543253597268168181750148367250952249696613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e0f7f13a3ea19e1
  have hBridge7 : q11EdgeS001G003082P05AtanP6 = N3.frac (752545093258232114691005057797231311754286669731063778995101877716396493594336908140880713695827814986968955155011050935260455361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2471b62e37ae525c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (54917536081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54917536081 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G003082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (54917536081 : Int) * (8940066435314330763524344244310025667255873401568131814206872843273501866368040456543253597268168181750148367250952249696613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (490966421027911812282216453758760513531560527789786080886469927768651596897487702197481841965107669154039938685607408954321865730993653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanH0) = N3.frac (490966421027911812282216453758760513531560527789786080886469927768651596897487702197481841965107669154039938685607408954321865730993653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (54917536081 : Int) * (752545093258232114691005057797231311754286669731063778995101877716396493594336908140880713695827814986968955155011050935260455361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (41327922311588472008816200427732940945168997591373025649475717291761054322268882530096799225507654888710260139552190337690894852420207380241 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanP6) = N3.frac (41327922311588472008816200427732940945168997591373025649475717291761054322268882530096799225507654888710260139552190337690894852420207380241) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (41327922311588472008816200427732940945168997591373025649475717291761054322268882530096799225507654888710260139552190337690894852420207380241 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (41327922311588472008816200427732940945168997591373025649475717291761054322268882530096799225507654888710260139552190337690894852420207380241 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanP6) / (13 : Rat)) = N3.frac (41327922311588472008816200427732940945168997591373025649475717291761054322268882530096799225507654888710260139552190337690894852420207380241) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((490966421027911812282216453758760513531560527789786080886469927768651596897487702197481841965107669154039938685607408954321865730993653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (41327922311588472008816200427732940945168997591373025649475717291761054322268882530096799225507654888710260139552190337690894852420207380241 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanH0) - ((q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanP6) / (13 : Rat))) = N3.frac (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((490966421027911812282216453758760513531560527789786080886469927768651596897487702197481841965107669154039938685607408954321865730993653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (41327922311588472008816200427732940945168997591373025649475717291761054322268882530096799225507654888710260139552190337690894852420207380241 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7716045778277582287143731850124352155317280126265501893618109572370743815570558911920706897797725450325664136510665909802775677624776629349086683598094919247129 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanH0) + ((q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanP6) / (13 : Rat))) = N3.frac (7716045778277582287143731850124352155317280126265501893618109572370743815570558911920706897797725450325664136510665909802775677624776629349086683598094919247129) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27458768041 : Int) * 1099511627776 - (54917536081 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G003082P05AtanUp - q11EdgeS001G003082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7716045778277582287143731850124352155317280126265501893618109572370743815570558911920706897797725450325664136510665909802775677624776629349086683598094919247129 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanH0) + ((q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P05AtanUp - q11EdgeS001G003082P05AtanDown)) = N3.frac (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G003082P05AtanSeries.lo = N3.frac (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed1d4d888caa3050
  have hBridge52 : q11EdgeS001G003082P05AtanSeries.hi = N3.frac (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e624b741f77eed2
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanH0) - ((q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanP6) / (13 : Rat))) = q11EdgeS001G003082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanH0) + ((q11EdgeS001G003082P05AtanDown * q11EdgeS001G003082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P05AtanUp - q11EdgeS001G003082P05AtanDown)) = q11EdgeS001G003082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c381b355ee4d5fd1 : q11EdgeS001G003082P05AtanShifted.lo = N3.frac (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c52c44a523af3b5 : q11EdgeS001G003082P05AtanShifted.hi = N3.frac (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P05AtanShifted_exact : atanS q11EdgeS001G003082P05AtanReduced = q11EdgeS001G003082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082P05AtanReduced q11EdgeS001G003082P05AtanRatio q11EdgeS001G003082P05AtanIndex q11EdgeS001G003082P05AtanSeries q11EdgeS001G003082P05AtanShifted
    q11EdgeS001G003082P05AtanIndex_exact q11EdgeS001G003082P05AtanRatio_exact q11EdgeS001G003082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P05AtanSeries.lo = N3.frac (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed1d4d888caa3050
  have hBridge5 : q11EdgeS001G003082P05AtanSeries.hi = N3.frac (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e624b741f77eed2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G003082P05AtanSeries.lo) = N3.frac (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G003082P05AtanSeries.hi) = N3.frac (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G003082P05AtanShifted.lo = N3.frac (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c381b355ee4d5fd1
  have hBridge17 : q11EdgeS001G003082P05AtanShifted.hi = N3.frac (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c52c44a523af3b5
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G003082P05AtanSeries.lo) = q11EdgeS001G003082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G003082P05AtanSeries.hi) = q11EdgeS001G003082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G003082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_14b5d0ec2dac5fa0 : q11EdgeS001G003082P05AtanPositive.lo = N3.frac (4485102702030253197438061519606379400657635805521142782720240387189282751271188610438563779106092951888785882236932520853574097811621443430374760125212949304140843046770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e86240f460a62b47 : q11EdgeS001G003082P05AtanPositive.hi = N3.frac (4485102702032935300607017275142881349106593276303771409487155731741187552764422857992899845875159641650004246497471210160726794598341292680940866310311160146261843198613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P05AtanPositive_exact : atanP q11EdgeS001G003082P05AtanMagnitude = q11EdgeS001G003082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082P05AtanMagnitude q11EdgeS001G003082P05AtanReduced q11EdgeS001G003082P05AtanShifted q11EdgeS001G003082P05AtanPositive
    q11EdgeS001G003082P05AtanReduced_exact q11EdgeS001G003082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P05AtanMagnitude = N3.frac (239102802948549667093) (11942517456250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11942517456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11942517456249999999 rfl
  have hInt7 : (1 : Int) * 11942517456250000000 < (239102802948549667093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227160285492299667092 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082P05AtanShifted.lo = N3.frac (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c381b355ee4d5fd1
  have hBridge24 : q11EdgeS001G003082P05AtanShifted.hi = N3.frac (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c52c44a523af3b5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7716045778418201450592715720186936202533313302507947496954453197861194540816883781895843240156044638738159132351560313915139438953102083413560224409716760225049 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4485102702030253197438061519606379400657635805521142782720240387189282751271188610438563779106092951888785882236932520853574097811621443430374760125212949304140843046770999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P05AtanShifted.hi) = N3.frac (4485102702030253197438061519606379400657635805521142782720240387189282751271188610438563779106092951888785882236932520853574097811621443430374760125212949304140843046770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7716045778277582000741230230816241134221011162076221143596956264155676064703838080016600444474369516754845503742617531040672910528097589151185356326057774176999 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4485102702032935300607017275142881349106593276303771409487155731741187552764422857992899845875159641650004246497471210160726794598341292680940866310311160146261843198613749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P05AtanShifted.lo) = N3.frac (4485102702032935300607017275142881349106593276303771409487155731741187552764422857992899845875159641650004246497471210160726794598341292680940866310311160146261843198613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082P05AtanPositive.lo = N3.frac (4485102702030253197438061519606379400657635805521142782720240387189282751271188610438563779106092951888785882236932520853574097811621443430374760125212949304140843046770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14b5d0ec2dac5fa0
  have hBridge46 : q11EdgeS001G003082P05AtanPositive.hi = N3.frac (4485102702032935300607017275142881349106593276303771409487155731741187552764422857992899845875159641650004246497471210160726794598341292680940866310311160146261843198613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e86240f460a62b47
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4485102702030253197438061519606379400657635805521142782720240387189282751271188610438563779106092951888785882236932520853574097811621443430374760125212949304140843046770999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4485102702030253197438061519606379400657635805521142782720240387189282751271188610438563779106092951888785882236932520853574097811621443430374760125212949304140843046770999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P05AtanShifted.hi) = q11EdgeS001G003082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4485102702032935300607017275142881349106593276303771409487155731741187552764422857992899845875159641650004246497471210160726794598341292680940866310311160146261843198613749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4485102702032935300607017275142881349106593276303771409487155731741187552764422857992899845875159641650004246497471210160726794598341292680940866310311160146261843198613749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P05AtanShifted.lo) = q11EdgeS001G003082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082P05AtanValue_exact : atanI q11EdgeS001G003082P05AtanArgument = q11EdgeS001G003082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082P05AtanArgument q11EdgeS001G003082P05AtanMagnitude q11EdgeS001G003082P05AtanPositive q11EdgeS001G003082P05AtanValue
    q11EdgeS001G003082P05AtanMagnitude_exact q11EdgeS001G003082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P05AtanArgument = N3.frac (239102802948549667093) (11942517456250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11942517456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11942517456249999999 rfl
  have hInt7 : (0 : Int) * 11942517456250000000 ≤ (239102802948549667093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239102802948549667093 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P05AtanPositive.lo = N3.frac (4485102702030253197438061519606379400657635805521142782720240387189282751271188610438563779106092951888785882236932520853574097811621443430374760125212949304140843046770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14b5d0ec2dac5fa0
  have hBridge10 : q11EdgeS001G003082P05AtanPositive.hi = N3.frac (4485102702032935300607017275142881349106593276303771409487155731741187552764422857992899845875159641650004246497471210160726794598341292680940866310311160146261843198613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e86240f460a62b47
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1672236889885 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4485102702030253197438061519606379400657635805521142782720240387189282751271188610438563779106092951888785882236932520853574097811621443430374760125212949304140843046770999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 932857267704454209782582598513452301360758236358338865791320274719295298099882753409707417450758968477638823635257906750232757478227003263458636207005251520112748749737951232 rfl
  have hInt13 : (4485102702030253197438061519606379400657635805521142782720240387189282751271188610438563779106092951888785882236932520853574097811621443430374760125212949304140843046770999307 : Int) * 1099511627776 < ((1672236889885 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2016140330949180000912299999358531774871214582921858203054176918798511639081088553084630608725648086699594990095260961221971068943961147338285034298263586879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G003082P05AtanPositive.lo) = N3.frac (1672236889885) 1099511627776 := root129_rdn_cert (1672236889885 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1672236889887 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4485102702032935300607017275142881349106593276303771409487155731741187552764422857992899845875159641650004246497471210160726794598341292680940866310311160146261843198613749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 932863290212530719150881524750335375532747497664796427602564692417631340257507227117306534931548358389401852637726322532535080235311953733110323147449034425878453218101428223 rfl
  have hInt17 : (4485102702032935300607017275142881349106593276303771409487155731741187552764422857992899845875159641650004246497471210160726794598341292680940866310311160146261843198613749749 : Int) * 1099511627776 ≤ (1672236889887 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2016134308441103491544001073121648700699225321615400641242932501100175596923464079377031491244858696787831961092792545439668746186876196868633347357819803974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G003082P05AtanPositive.hi) = N3.frac (1672236889887) 1099511627776 := root129_rup_cert (1672236889887 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082P05AtanValue.lo = N3.frac (1672236889885) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G003082P05AtanValue.hi = N3.frac (1672236889887) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672236889885 : Int) * 1099511627776 = (1672236889885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082P05AtanPositive.lo) = q11EdgeS001G003082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672236889887 : Int) * 1099511627776 = (1672236889887 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082P05AtanPositive.hi) = q11EdgeS001G003082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082P05 : EV := ⟨⟨((-837755641231 : Rat) / 1099511627776), ((-209438910307 : Rat) / 274877906944)⟩, ⟨((935835574943 : Rat) / 2199023255552), ((935835574945 : Rat) / 2199023255552)⟩, ⟨((1672236889885 : Rat) / 1099511627776), ((1672236889887 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G003082P05AtU_exact : edge q11EdgeS001G003082P05U q11EdgeS001G003082Y = q11EdgeS001G003082P05 := by
  refine q11Edge082_exact q11EdgeS001G003082P05U q11EdgeS001G003082Y q11EdgeS001G003082P05LogArgument q11EdgeS001G003082P05AtanArgument q11EdgeS001G003082P05LogValue q11EdgeS001G003082P05AtanValue q11EdgeS001G003082P05
    q11EdgeS001G003082P05LogArgument_exact q11EdgeS001G003082P05AtanArgument_exact q11EdgeS001G003082P05LogValue_exact q11EdgeS001G003082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P05U = N3.frac (239102802948549667093) (156424060721274222500) := rfl
  have hBridge5 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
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
  have hInt17 : 0 < (156424060721274222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156424060721274222499 rfl
  have hInt18 : (0 : Int) * 156424060721274222500 ≤ (239102802948549667093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239102802948549667093 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082P05LogValue.lo = N3.frac (935835574943) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G003082P05LogValue.hi = N3.frac (935835574945) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (935835574943 : Int) * (2199023255552 : Int) = (935835574943 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P05LogValue.lo) = N3.frac (935835574943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (935835574945 : Int) * (2199023255552 : Int) = (935835574945 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P05LogValue.hi) = N3.frac (935835574945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082P05AtanValue.lo = N3.frac (1672236889885) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G003082P05AtanValue.hi = N3.frac (1672236889887) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((935835574943 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263187680609 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1263187680609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (239102802948549667093 : Int) * (-1263187680609 : Int) * (343980147253960170027687608320000 : Int) = (-302031715083689220335645761499637 : Int) * 156424060721274222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P05LogValue.lo) - (1 : Rat))) = N3.frac (-302031715083689220335645761499637) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (1672236889885 : Int) * (2149875920337251062673047552 : Int) = (249633978105460269437890625 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082P05AtanValue.lo) = N3.frac (249633978105460269437890625) (2149875920337251062673047552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (26460011327227705386745200640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-302031715083689220335645761499637 : Int) * 2149875920337251062673047552 + (249633978105460269437890625 : Int) * 343980147253960170027687608320000) * (26460011327227705386745200640000 : Int) = (-20160790660524275171198712423049 : Int) * 343980147253960170027687608320000 * 2149875920337251062673047552 := rfl
  have hBridge57 : ((q11EdgeS001G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P05AtanValue.lo)) = N3.frac (-20160790660524275171198712423049) (26460011327227705386745200640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((935835574945 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263187680607 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1263187680607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (239102802948549667093 : Int) * (-1263187680607 : Int) * (343980147253960170027687608320000 : Int) = (-302031715083211014729748662165451 : Int) * 156424060721274222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P05LogValue.hi) - (1 : Rat))) = N3.frac (-302031715083211014729748662165451) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (1672236889887 : Int) * (2149875920337251062673047552 : Int) = (249633978105758832374296875 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082P05AtanValue.hi) = N3.frac (249633978105758832374296875) (2149875920337251062673047552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (26460011327227705386745200640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-302031715083211014729748662165451 : Int) * 2149875920337251062673047552 + (249633978105758832374296875 : Int) * 343980147253960170027687608320000) * (26460011327227705386745200640000 : Int) = (-20160790660483815503835474012727 : Int) * 343980147253960170027687608320000 * 2149875920337251062673047552 := rfl
  have hBridge77 : ((q11EdgeS001G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P05AtanValue.hi)) = N3.frac (-20160790660483815503835474012727) (26460011327227705386745200640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (26460011327227705386745200640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-837755641231 : Int) * 26460011327227705386745200640000 ≤ (-20160790660524275171198712423049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16945676774241040753032456830976 rfl
  have hInt80 : (-20160790660524275171198712423049 : Int) * 1099511627776 < ((-837755641231 : Int)+1) * 26460011327227705386745200640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9514334552986664633712743809023 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P05AtanValue.lo))) = N3.frac (-837755641231) 1099511627776 := root129_rdn_cert (-837755641231 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (26460011327227705386745200640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-837755641228 : Int)-1) * 26460011327227705386745200640000 < (-20160790660483815503835474012727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8511528841615396375450875854847 rfl
  have hInt84 : (-20160790660483815503835474012727 : Int) * 1099511627776 ≤ (-837755641228 : Int) * 26460011327227705386745200640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17948482485612309011294324785152 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P05AtanValue.hi))) = N3.frac (-837755641228) 1099511627776 := root129_rup_cert (-837755641228 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082P05.g.lo = N3.frac (-837755641231) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-837755641231 : Int) * 1099511627776 = (-837755641231 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P05AtanValue.lo))) = q11EdgeS001G003082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082P05.g.hi = N3.frac (-209438910307) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-837755641228 : Int) * 274877906944 = (-209438910307 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P05AtanValue.hi))) = q11EdgeS001G003082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082P05.l.lo = N3.frac (935835574943) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (935835574943 : Int) * 2199023255552 = (935835574943 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P05LogValue.lo) = q11EdgeS001G003082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082P05.l.hi = N3.frac (935835574945) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (935835574945 : Int) * 2199023255552 = (935835574945 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P05LogValue.hi) = q11EdgeS001G003082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082P05.a.lo = N3.frac (1672236889885) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1672236889885 : Int) * 1099511627776 = (1672236889885 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G003082P05AtanValue.lo = q11EdgeS001G003082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082P05.a.hi = N3.frac (1672236889887) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1672236889887 : Int) * 1099511627776 = (1672236889887 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G003082P05AtanValue.hi = q11EdgeS001G003082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082P05_exact : edge (q11EdgeS001G003082X - pinnedEdge 5) q11EdgeS001G003082Y = q11EdgeS001G003082P05 := by
  rw [q11EdgeS001G003082P05U_exact]
  exact q11EdgeS001G003082P05AtU_exact

end Li2Lean.P0.Q11Data
end
