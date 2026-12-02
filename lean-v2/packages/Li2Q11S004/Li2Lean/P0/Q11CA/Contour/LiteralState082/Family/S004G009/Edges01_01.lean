/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G009.Coordinates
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
def q11EdgeS004G009082P01U : Rat := ((77336193412407591647 : Rat) / 42899836419635202500)
def q11EdgeS004G009082P01LogArgument : Rat := ((6766956183326353086754322015078704172609 : Rat) / 1840395964831458910247283177216006250000)
def q11EdgeS004G009082P01AtanArgument : Rat := ((77336193412407591647 : Rat) / 28036928715625000000)
theorem q11EdgeS004G009082P01U_exact : q11EdgeS004G009082X - pinnedEdge 1 = q11EdgeS004G009082P01U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 32 - (12 : Int) * 85799672839270405000) * (42899836419635202500 : Int) = (77336193412407591647 : Int) * 85799672839270405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G009082X - pinnedEdge 1) = N3.frac (77336193412407591647) (42899836419635202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082P01U = N3.frac (77336193412407591647) (42899836419635202500) := rfl
  have hInt9 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77336193412407591647 : Int) * 42899836419635202500 = (77336193412407591647 : Int) * 42899836419635202500 := rfl
  have hBridge12 : (q11EdgeS004G009082X - pinnedEdge 1) = q11EdgeS004G009082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082P01LogArgument_exact : q11EdgeS004G009082P01U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082P01LogArgument := by
  have hBridge1 : q11EdgeS004G009082P01U = N3.frac (77336193412407591647) (42899836419635202500) := rfl
  have hInt2 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (77336193412407591647 : Int) * (77336193412407591647 : Int) * (1840395964831458910247283177216006250000 : Int) = (5980886811521315374635181390078704172609 : Int) * 42899836419635202500 * 42899836419635202500 := rfl
  have hBridge6 : (q11EdgeS004G009082P01U * q11EdgeS004G009082P01U) = N3.frac (5980886811521315374635181390078704172609) (1840395964831458910247283177216006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01U ^ 2) = (q11EdgeS004G009082P01U * q11EdgeS004G009082P01U) := pow_two q11EdgeS004G009082P01U
  have hBridge8 : (q11EdgeS004G009082P01U ^ 2) = N3.frac (5980886811521315374635181390078704172609) (1840395964831458910247283177216006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt10 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (294463354373033425639565308354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11214771486250000 : Int) * (11214771486250000 : Int) * (294463354373033425639565308354561 : Int) = (125771099488806033939062500000000 : Int) * 17159934567854081 * 17159934567854081 := rfl
  have hBridge14 : (q11EdgeS004G009082Y * q11EdgeS004G009082Y) = N3.frac (125771099488806033939062500000000) (294463354373033425639565308354561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G009082Y ^ 2) = (q11EdgeS004G009082Y * q11EdgeS004G009082Y) := pow_two q11EdgeS004G009082Y
  have hBridge16 : (q11EdgeS004G009082Y ^ 2) = N3.frac (125771099488806033939062500000000) (294463354373033425639565308354561) := hBridge15.trans hBridge14
  have hInt17 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (294463354373033425639565308354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5980886811521315374635181390078704172609 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 1840395964831458910247283177216006250000) * (1840395964831458910247283177216006250000 : Int) = (6766956183326353086754322015078704172609 : Int) * 1840395964831458910247283177216006250000 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082P01U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (6766956183326353086754322015078704172609) (1840395964831458910247283177216006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082P01LogArgument = N3.frac (6766956183326353086754322015078704172609) (1840395964831458910247283177216006250000) := rfl
  have hInt23 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6766956183326353086754322015078704172609 : Int) * 1840395964831458910247283177216006250000 = (6766956183326353086754322015078704172609 : Int) * 1840395964831458910247283177216006250000 := rfl
  have hBridge26 : ((q11EdgeS004G009082P01U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082P01AtanArgument_exact : q11EdgeS004G009082P01U / q11EdgeS004G009082Y = q11EdgeS004G009082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G009082P01U = N3.frac (77336193412407591647) (42899836419635202500) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28036928715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (77336193412407591647 : Int) * 17159934567854081 * (28036928715625000000 : Int) = (77336193412407591647 : Int) * 42899836419635202500 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082P01U / q11EdgeS004G009082Y) = N3.frac (77336193412407591647) (28036928715625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082P01AtanArgument = N3.frac (77336193412407591647) (28036928715625000000) := rfl
  have hInt10 : (28036928715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (28036928715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77336193412407591647 : Int) * 28036928715625000000 = (77336193412407591647 : Int) * 28036928715625000000 := rfl
  have hBridge13 : (q11EdgeS004G009082P01U / q11EdgeS004G009082Y) = q11EdgeS004G009082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082P01LogK : Int := 2
def q11EdgeS004G009082P01LogDown : Rat := ((1010699212343 : Rat) / 1099511627776)
def q11EdgeS004G009082P01LogUp : Rat := ((126337401543 : Rat) / 137438953472)
def q11EdgeS004G009082P01LogY : Rat := ((-88812415433 : Rat) / 2110210840119)
theorem q11EdgeS004G009082P01LogK_exact : logRed q11EdgeS004G009082P01LogArgument = q11EdgeS004G009082P01LogK := by
  have hBridge1 : q11EdgeS004G009082P01LogArgument = N3.frac (6766956183326353086754322015078704172609) (1840395964831458910247283177216006250000) := rfl
  have hInt2 : (1840395964831458910247283177216006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-612479944780116645412708912497866475711 : Int) * 6766956183326353086754322015078704172609 + (2252028926760200237214529198028132074408 : Int) * 1840395964831458910247283177216006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082P01LogArgument.num = (6766956183326353086754322015078704172609 : Int) ∧ q11EdgeS004G009082P01LogArgument.den = (1840395964831458910247283177216006250000 : Nat) := N3.canonical hInt2 (-612479944780116645412708912497866475711) (2252028926760200237214529198028132074408) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6766956183326353086754322015078704172609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6766956183326353086754322015078704172609 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6766956183326353086754322015078704172609 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1840395964831458910247283177216006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1840395964831458910247283177216006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1840395964831458910247283177216006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6766956183326353086754322015078704172609 : Int) * 1 * (7361583859325835640989132708864025000000 : Int) = (6766956183326353086754322015078704172609 : Int) * 1840395964831458910247283177216006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082P01LogArgument / pow2z (2 : Int)) = N3.frac (6766956183326353086754322015078704172609) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6766956183326353086754322015078704172609 : Int) * 3 ≤ (4 : Int) * 7361583859325835640989132708864025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9145466887324283303693564790219987482173 rfl
  have hBridge42 : (q11EdgeS004G009082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt45 : (2 : Int) * 7361583859325835640989132708864025000000 ≤ (6766956183326353086754322015078704172609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5577700831327387978284700627508062517827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G009082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G009082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6766956183326353086754322015078704172609 : Int) - (Nat.log2 1840395964831458910247283177216006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G009082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G009082P01LogDown_exact : rdn (q11EdgeS004G009082P01LogArgument / pow2z q11EdgeS004G009082P01LogK) = q11EdgeS004G009082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G009082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P01LogArgument = N3.frac (6766956183326353086754322015078704172609) (1840395964831458910247283177216006250000) := rfl
  have hInt10 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6766956183326353086754322015078704172609 : Int) * 1 * (7361583859325835640989132708864025000000 : Int) = (6766956183326353086754322015078704172609 : Int) * 1840395964831458910247283177216006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P01LogArgument / pow2z q11EdgeS004G009082P01LogK) = N3.frac (6766956183326353086754322015078704172609) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7361583859325835640989132708864025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1010699212343 : Int) * 7361583859325835640989132708864025000000 ≤ (6766956183326353086754322015078704172609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462555316973789130890439789424287787584 rfl
  have hInt18 : (6766956183326353086754322015078704172609 : Int) * 1099511627776 < ((1010699212343 : Int)+1) * 7361583859325835640989132708864025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6899028542352046510098692919439737212415 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082P01LogArgument / pow2z q11EdgeS004G009082P01LogK)) = N3.frac (1010699212343) 1099511627776 := root129_rdn_cert (1010699212343 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P01LogDown = N3.frac (1010699212343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1010699212343 : Int) * 1099511627776 = (1010699212343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082P01LogArgument / pow2z q11EdgeS004G009082P01LogK)) = q11EdgeS004G009082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P01LogUp_exact : rup (q11EdgeS004G009082P01LogArgument / pow2z q11EdgeS004G009082P01LogK) = q11EdgeS004G009082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G009082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P01LogArgument = N3.frac (6766956183326353086754322015078704172609) (1840395964831458910247283177216006250000) := rfl
  have hInt10 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6766956183326353086754322015078704172609 : Int) * 1 * (7361583859325835640989132708864025000000 : Int) = (6766956183326353086754322015078704172609 : Int) * 1840395964831458910247283177216006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P01LogArgument / pow2z q11EdgeS004G009082P01LogK) = N3.frac (6766956183326353086754322015078704172609) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7361583859325835640989132708864025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1010699212344 : Int)-1) * 7361583859325835640989132708864025000000 < (6766956183326353086754322015078704172609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462555316973789130890439789424287787583 rfl
  have hInt18 : (6766956183326353086754322015078704172609 : Int) * 1099511627776 ≤ (1010699212344 : Int) * 7361583859325835640989132708864025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6899028542352046510098692919439737212416 rfl
  have hBridge19 : (rup (q11EdgeS004G009082P01LogArgument / pow2z q11EdgeS004G009082P01LogK)) = N3.frac (1010699212344) 1099511627776 := root129_rup_cert (1010699212344 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P01LogUp = N3.frac (126337401543) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1010699212344 : Int) * 137438953472 = (126337401543 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082P01LogArgument / pow2z q11EdgeS004G009082P01LogK)) = q11EdgeS004G009082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P01LogY_exact : logCoordinate q11EdgeS004G009082P01LogDown = q11EdgeS004G009082P01LogY := by
  have hBridge1 : q11EdgeS004G009082P01LogDown = N3.frac (1010699212343) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1010699212343 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-88812415433 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082P01LogDown - (1 : Rat)) = N3.frac (-88812415433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1010699212343 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2110210840119 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082P01LogDown + (1 : Rat)) = N3.frac (2110210840119) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-88812415433 : Int) * 1099511627776 * (2110210840119 : Int) = (-88812415433 : Int) * 1099511627776 * (2110210840119 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082P01LogDown - (1 : Rat)) / (q11EdgeS004G009082P01LogDown + (1 : Rat))) = N3.frac (-88812415433) (2110210840119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082P01LogDown = ((q11EdgeS004G009082P01LogDown - (1 : Rat)) / (q11EdgeS004G009082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082P01LogDown = N3.frac (-88812415433) (2110210840119) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hInt23 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-88812415433 : Int) * 2110210840119 = (-88812415433 : Int) * 2110210840119 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082P01LogDown = q11EdgeS004G009082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082P01LogH0 : Rat := ((10706198662540121314918137398644130716766769236452215002827486885040214300502638509561981228779855460375457947157835295653684 : Rat) / 10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895)
def q11EdgeS004G009082P01LogH1 : Rat := ((801802904285692293438014481769919479758727370480835163588701387259631621399478333383714934409331701 : Rat) / 2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695)
def q11EdgeS004G009082P01LogH2 : Rat := ((108057561725947485737703346611944318729943869112386992896745272560439646624 : Rat) / 539604146248385128096957128703141355562564888785225913583257394562532204495)
def q11EdgeS004G009082P01LogH3 : Rat := ((24269026243100850495954207365477367024514028543135 : Rat) / 169649121245611117743356455523558883560593677510213)
def q11EdgeS004G009082P01LogH4 : Rat := ((605603413500351698376212 : Rat) / 5442543076368121508808419)
def q11EdgeS004G009082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P01LogP1 : Rat := ((7887645135043776577489 : Rat) / 4452989789755735779934161)
def q11EdgeS004G009082P01LogP2 : Rat := ((62214945776379756441918039120766650421545121 : Rat) / 19829118067668831944028676619636752623965494773921)
def q11EdgeS004G009082P01LogP3 : Rat := ((490729414380074141206333353013425319635103247539902079504566381169 : Rat) / 88298860295190293688592984696877676364783345437582422222714846382959815281)
def q11EdgeS004G009082P01LogP4 : Rat := ((3870699477957873295060179209624665992071399510843130046301022298715122351729589038904641 : Rat) / 393193923341550511659698864818432415680686517223483639764735717294531390095704157648034762901714241)
def q11EdgeS004G009082P01LogP5 : Rat := ((30530703906530905006361296762802987584450283889750851138185684258182052429029271277032123580307269052418226449 : Rat) / 1750888526033923904170263875471028158044210212187092363094294634603503610081118081709051659155238976742138263504557016086801)
def q11EdgeS004G009082P01LogP6 : Rat := ((240815358137810517325930791639598507329622053211193570126387251633450239239946458461306127364037611290298229113886333707980597806561 : Rat) / 7796688729429532918673220593421268059910600614563013106752479448841811634453984806603484269660150684597886590399483688050569879650943572057641108961)
theorem q11EdgeS004G009082P01LogH6_exact : hsum (q11EdgeS004G009082P01LogY ^ 2) 6 0 = q11EdgeS004G009082P01LogH6 := by
  have hBridge1 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hInt2 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88812415433 : Int) * (-88812415433 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 2110210840119 * 2110210840119 := rfl
  have hBridge6 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01LogY ^ 2) = (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) := pow_two q11EdgeS004G009082P01LogY
  have hBridge8 : (q11EdgeS004G009082P01LogY ^ 2) = N3.frac (7887645135043776577489) (4452989789755735779934161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082P01LogH5_exact : hsum (q11EdgeS004G009082P01LogY ^ 2) 5 1 = q11EdgeS004G009082P01LogH5 := by
  have hBridge1 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hInt2 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88812415433 : Int) * (-88812415433 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 2110210840119 * 2110210840119 := rfl
  have hBridge6 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01LogY ^ 2) = (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) := pow_two q11EdgeS004G009082P01LogY
  have hBridge8 : (q11EdgeS004G009082P01LogY ^ 2) = N3.frac (7887645135043776577489) (4452989789755735779934161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7887645135043776577489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4452989789755735779934161 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH6)) = q11EdgeS004G009082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P01LogY ^ 2) 5 0 q11EdgeS004G009082P01LogH6 q11EdgeS004G009082P01LogH5 q11EdgeS004G009082P01LogH6_exact hBridge32
theorem q11EdgeS004G009082P01LogH4_exact : hsum (q11EdgeS004G009082P01LogY ^ 2) 4 2 = q11EdgeS004G009082P01LogH4 := by
  have hBridge1 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hInt2 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88812415433 : Int) * (-88812415433 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 2110210840119 * 2110210840119 := rfl
  have hBridge6 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01LogY ^ 2) = (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) := pow_two q11EdgeS004G009082P01LogY
  have hBridge8 : (q11EdgeS004G009082P01LogY ^ 2) = N3.frac (7887645135043776577489) (4452989789755735779934161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P01LogH4 = N3.frac (605603413500351698376212) (5442543076368121508808419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48982887687313093579275771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7887645135043776577489 : Int) * (1 : Int) * (48982887687313093579275771 : Int) = (7887645135043776577489 : Int) * 4452989789755735779934161 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH5) = N3.frac (7887645135043776577489) (48982887687313093579275771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48982887687313093579275771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5442543076368121508808419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48982887687313093579275771 + (7887645135043776577489 : Int) * 9) * (5442543076368121508808419 : Int) = (605603413500351698376212 : Int) * 9 * 48982887687313093579275771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH5)) = N3.frac (605603413500351698376212) (5442543076368121508808419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5442543076368121508808419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5442543076368121508808419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (605603413500351698376212 : Int) * 5442543076368121508808419 = (605603413500351698376212 : Int) * 5442543076368121508808419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH5)) = q11EdgeS004G009082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P01LogY ^ 2) 4 1 q11EdgeS004G009082P01LogH5 q11EdgeS004G009082P01LogH4 q11EdgeS004G009082P01LogH5_exact hBridge32
theorem q11EdgeS004G009082P01LogH3_exact : hsum (q11EdgeS004G009082P01LogY ^ 2) 3 3 = q11EdgeS004G009082P01LogH3 := by
  have hBridge1 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hInt2 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88812415433 : Int) * (-88812415433 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 2110210840119 * 2110210840119 := rfl
  have hBridge6 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01LogY ^ 2) = (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) := pow_two q11EdgeS004G009082P01LogY
  have hBridge8 : (q11EdgeS004G009082P01LogY ^ 2) = N3.frac (7887645135043776577489) (4452989789755735779934161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P01LogH3 = N3.frac (24269026243100850495954207365477367024514028543135) (169649121245611117743356455523558883560593677510213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P01LogH4 = N3.frac (605603413500351698376212) (5442543076368121508808419) := rfl
  have hInt19 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5442543076368121508808419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24235588749373016820479493646222697651513382501459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7887645135043776577489 : Int) * (605603413500351698376212 : Int) * (24235588749373016820479493646222697651513382501459 : Int) = (4776784818261953639244817036381339000092291668 : Int) * 4452989789755735779934161 * 5442543076368121508808419 := rfl
  have hBridge23 : ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH4) = N3.frac (4776784818261953639244817036381339000092291668) (24235588749373016820479493646222697651513382501459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24235588749373016820479493646222697651513382501459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (169649121245611117743356455523558883560593677510213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24235588749373016820479493646222697651513382501459 + (4776784818261953639244817036381339000092291668 : Int) * 7) * (169649121245611117743356455523558883560593677510213 : Int) = (24269026243100850495954207365477367024514028543135 : Int) * 7 * 24235588749373016820479493646222697651513382501459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH4)) = N3.frac (24269026243100850495954207365477367024514028543135) (169649121245611117743356455523558883560593677510213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (169649121245611117743356455523558883560593677510213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169649121245611117743356455523558883560593677510213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24269026243100850495954207365477367024514028543135 : Int) * 169649121245611117743356455523558883560593677510213 = (24269026243100850495954207365477367024514028543135 : Int) * 169649121245611117743356455523558883560593677510213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH4)) = q11EdgeS004G009082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P01LogY ^ 2) 3 2 q11EdgeS004G009082P01LogH4 q11EdgeS004G009082P01LogH3 q11EdgeS004G009082P01LogH4_exact hBridge32
theorem q11EdgeS004G009082P01LogH2_exact : hsum (q11EdgeS004G009082P01LogY ^ 2) 2 4 = q11EdgeS004G009082P01LogH2 := by
  have hBridge1 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hInt2 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88812415433 : Int) * (-88812415433 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 2110210840119 * 2110210840119 := rfl
  have hBridge6 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01LogY ^ 2) = (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) := pow_two q11EdgeS004G009082P01LogY
  have hBridge8 : (q11EdgeS004G009082P01LogY ^ 2) = N3.frac (7887645135043776577489) (4452989789755735779934161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P01LogH2 = N3.frac (108057561725947485737703346611944318729943869112386992896745272560439646624) (539604146248385128096957128703141355562564888785225913583257394562532204495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P01LogH3 = N3.frac (24269026243100850495954207365477367024514028543135) (169649121245611117743356455523558883560593677510213) := rfl
  have hInt19 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169649121245611117743356455523558883560593677510213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (107920829249677025619391425740628271112512977757045182716651478912506440899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7887645135043776577489 : Int) * (24269026243100850495954207365477367024514028543135 : Int) * (107920829249677025619391425740628271112512977757045182716651478912506440899 : Int) = (27346495254092023662384174263209523486178271068362036018758729586641145 : Int) * 4452989789755735779934161 * 169649121245611117743356455523558883560593677510213 := rfl
  have hBridge23 : ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH3) = N3.frac (27346495254092023662384174263209523486178271068362036018758729586641145) (107920829249677025619391425740628271112512977757045182716651478912506440899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (107920829249677025619391425740628271112512977757045182716651478912506440899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (539604146248385128096957128703141355562564888785225913583257394562532204495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 107920829249677025619391425740628271112512977757045182716651478912506440899 + (27346495254092023662384174263209523486178271068362036018758729586641145 : Int) * 5) * (539604146248385128096957128703141355562564888785225913583257394562532204495 : Int) = (108057561725947485737703346611944318729943869112386992896745272560439646624 : Int) * 5 * 107920829249677025619391425740628271112512977757045182716651478912506440899 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH3)) = N3.frac (108057561725947485737703346611944318729943869112386992896745272560439646624) (539604146248385128096957128703141355562564888785225913583257394562532204495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (539604146248385128096957128703141355562564888785225913583257394562532204495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (539604146248385128096957128703141355562564888785225913583257394562532204495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108057561725947485737703346611944318729943869112386992896745272560439646624 : Int) * 539604146248385128096957128703141355562564888785225913583257394562532204495 = (108057561725947485737703346611944318729943869112386992896745272560439646624 : Int) * 539604146248385128096957128703141355562564888785225913583257394562532204495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH3)) = q11EdgeS004G009082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P01LogY ^ 2) 2 3 q11EdgeS004G009082P01LogH3 q11EdgeS004G009082P01LogH2 q11EdgeS004G009082P01LogH3_exact hBridge32
theorem q11EdgeS004G009082P01LogH1_exact : hsum (q11EdgeS004G009082P01LogY ^ 2) 1 5 = q11EdgeS004G009082P01LogH1 := by
  have hBridge1 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hInt2 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88812415433 : Int) * (-88812415433 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 2110210840119 * 2110210840119 := rfl
  have hBridge6 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01LogY ^ 2) = (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) := pow_two q11EdgeS004G009082P01LogY
  have hBridge8 : (q11EdgeS004G009082P01LogY ^ 2) = N3.frac (7887645135043776577489) (4452989789755735779934161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P01LogH1 = N3.frac (801802904285692293438014481769919479758727370480835163588701387259631621399478333383714934409331701) (2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P01LogH2 = N3.frac (108057561725947485737703346611944318729943869112386992896745272560439646624) (539604146248385128096957128703141355562564888785225913583257394562532204495) := rfl
  have hInt19 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (539604146248385128096957128703141355562564888785225913583257394562532204495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7887645135043776577489 : Int) * (108057561725947485737703346611944318729943869112386992896745272560439646624 : Int) * (2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695 : Int) = (852319701052362279368646028668262631402983544109230734610111289289900834155049285866343313247136 : Int) * 4452989789755735779934161 * 539604146248385128096957128703141355562564888785225913583257394562532204495 := rfl
  have hBridge23 : ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH2) = N3.frac (852319701052362279368646028668262631402983544109230734610111289289900834155049285866343313247136) (2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695 + (852319701052362279368646028668262631402983544109230734610111289289900834155049285866343313247136 : Int) * 3) * (2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695 : Int) = (801802904285692293438014481769919479758727370480835163588701387259631621399478333383714934409331701 : Int) * 3 * 2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH2)) = N3.frac (801802904285692293438014481769919479758727370480835163588701387259631621399478333383714934409331701) (2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (801802904285692293438014481769919479758727370480835163588701387259631621399478333383714934409331701 : Int) * 2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695 = (801802904285692293438014481769919479758727370480835163588701387259631621399478333383714934409331701 : Int) * 2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH2)) = q11EdgeS004G009082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P01LogY ^ 2) 1 4 q11EdgeS004G009082P01LogH2 q11EdgeS004G009082P01LogH1 q11EdgeS004G009082P01LogH2_exact hBridge32
theorem q11EdgeS004G009082P01LogH0_exact : hsum (q11EdgeS004G009082P01LogY ^ 2) 0 6 = q11EdgeS004G009082P01LogH0 := by
  have hBridge1 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hInt2 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88812415433 : Int) * (-88812415433 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 2110210840119 * 2110210840119 := rfl
  have hBridge6 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01LogY ^ 2) = (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) := pow_two q11EdgeS004G009082P01LogY
  have hBridge8 : (q11EdgeS004G009082P01LogY ^ 2) = N3.frac (7887645135043776577489) (4452989789755735779934161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P01LogH0 = N3.frac (10706198662540121314918137398644130716766769236452215002827486885040214300502638509561981228779855460375457947157835295653684) (10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P01LogH1 = N3.frac (801802904285692293438014481769919479758727370480835163588701387259631621399478333383714934409331701) (2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695) := rfl
  have hInt19 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7887645135043776577489 : Int) * (801802904285692293438014481769919479758727370480835163588701387259631621399478333383714934409331701 : Int) * (10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895 : Int) = (6324336777253011655413715210069750941040161975539450584575229129914461118028010228887756164506158062390781296653530678789 : Int) * 4452989789755735779934161 * 2402851753753919793475937507223753651381973160810177798562273827911025161695969852293545773288253695 := rfl
  have hBridge23 : ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH1) = N3.frac (6324336777253011655413715210069750941040161975539450584575229129914461118028010228887756164506158062390781296653530678789) (10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895 + (6324336777253011655413715210069750941040161975539450584575229129914461118028010228887756164506158062390781296653530678789 : Int) * 1) * (10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895 : Int) = (10706198662540121314918137398644130716766769236452215002827486885040214300502638509561981228779855460375457947157835295653684 : Int) * 1 * 10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH1)) = N3.frac (10706198662540121314918137398644130716766769236452215002827486885040214300502638509561981228779855460375457947157835295653684) (10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10706198662540121314918137398644130716766769236452215002827486885040214300502638509561981228779855460375457947157835295653684 : Int) * 10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895 = (10706198662540121314918137398644130716766769236452215002827486885040214300502638509561981228779855460375457947157835295653684 : Int) * 10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P01LogY ^ 2) * q11EdgeS004G009082P01LogH1)) = q11EdgeS004G009082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P01LogY ^ 2) 0 5 q11EdgeS004G009082P01LogH1 q11EdgeS004G009082P01LogH0 q11EdgeS004G009082P01LogH1_exact hBridge32
theorem q11EdgeS004G009082P01LogP0_exact : (q11EdgeS004G009082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P01LogP0 := by
  have hBridge1 : q11EdgeS004G009082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082P01LogP1_exact : (q11EdgeS004G009082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P01LogP1 := by
  have hBridge1 : q11EdgeS004G009082P01LogP1 = N3.frac (7887645135043776577489) (4452989789755735779934161) := rfl
  have hBridge2 : q11EdgeS004G009082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hInt4 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88812415433 : Int) * (-88812415433 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 2110210840119 * 2110210840119 := rfl
  have hBridge8 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P01LogY ^ 2) = (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) := pow_two q11EdgeS004G009082P01LogY
  have hBridge10 : (q11EdgeS004G009082P01LogY ^ 2) = N3.frac (7887645135043776577489) (4452989789755735779934161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7887645135043776577489 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 1 * 4452989789755735779934161 := rfl
  have hBridge15 : (q11EdgeS004G009082P01LogP0 * (q11EdgeS004G009082P01LogY ^ 2)) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7887645135043776577489 : Int) * 4452989789755735779934161 = (7887645135043776577489 : Int) * 4452989789755735779934161 := rfl
  have hBridge19 : (q11EdgeS004G009082P01LogP0 * (q11EdgeS004G009082P01LogY ^ 2)) = q11EdgeS004G009082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P01LogY ^ 2) 0 q11EdgeS004G009082P01LogP0 q11EdgeS004G009082P01LogP1 q11EdgeS004G009082P01LogP0_exact hBridge19
theorem q11EdgeS004G009082P01LogP2_exact : (q11EdgeS004G009082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P01LogP2 := by
  have hBridge1 : q11EdgeS004G009082P01LogP2 = N3.frac (62214945776379756441918039120766650421545121) (19829118067668831944028676619636752623965494773921) := rfl
  have hBridge2 : q11EdgeS004G009082P01LogP1 = N3.frac (7887645135043776577489) (4452989789755735779934161) := rfl
  have hBridge3 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hInt4 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88812415433 : Int) * (-88812415433 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 2110210840119 * 2110210840119 := rfl
  have hBridge8 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P01LogY ^ 2) = (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) := pow_two q11EdgeS004G009082P01LogY
  have hBridge10 : (q11EdgeS004G009082P01LogY ^ 2) = N3.frac (7887645135043776577489) (4452989789755735779934161) := hBridge9.trans hBridge8
  have hInt11 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19829118067668831944028676619636752623965494773921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7887645135043776577489 : Int) * (7887645135043776577489 : Int) * (19829118067668831944028676619636752623965494773921 : Int) = (62214945776379756441918039120766650421545121 : Int) * 4452989789755735779934161 * 4452989789755735779934161 := rfl
  have hBridge15 : (q11EdgeS004G009082P01LogP1 * (q11EdgeS004G009082P01LogY ^ 2)) = N3.frac (62214945776379756441918039120766650421545121) (19829118067668831944028676619636752623965494773921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19829118067668831944028676619636752623965494773921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19829118067668831944028676619636752623965494773921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62214945776379756441918039120766650421545121 : Int) * 19829118067668831944028676619636752623965494773921 = (62214945776379756441918039120766650421545121 : Int) * 19829118067668831944028676619636752623965494773921 := rfl
  have hBridge19 : (q11EdgeS004G009082P01LogP1 * (q11EdgeS004G009082P01LogY ^ 2)) = q11EdgeS004G009082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P01LogY ^ 2) 1 q11EdgeS004G009082P01LogP1 q11EdgeS004G009082P01LogP2 q11EdgeS004G009082P01LogP1_exact hBridge19
theorem q11EdgeS004G009082P01LogP3_exact : (q11EdgeS004G009082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P01LogP3 := by
  have hBridge1 : q11EdgeS004G009082P01LogP3 = N3.frac (490729414380074141206333353013425319635103247539902079504566381169) (88298860295190293688592984696877676364783345437582422222714846382959815281) := rfl
  have hBridge2 : q11EdgeS004G009082P01LogP2 = N3.frac (62214945776379756441918039120766650421545121) (19829118067668831944028676619636752623965494773921) := rfl
  have hBridge3 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hInt4 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88812415433 : Int) * (-88812415433 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 2110210840119 * 2110210840119 := rfl
  have hBridge8 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P01LogY ^ 2) = (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) := pow_two q11EdgeS004G009082P01LogY
  have hBridge10 : (q11EdgeS004G009082P01LogY ^ 2) = N3.frac (7887645135043776577489) (4452989789755735779934161) := hBridge9.trans hBridge8
  have hInt11 : (19829118067668831944028676619636752623965494773921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88298860295190293688592984696877676364783345437582422222714846382959815281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62214945776379756441918039120766650421545121 : Int) * (7887645135043776577489 : Int) * (88298860295190293688592984696877676364783345437582422222714846382959815281 : Int) = (490729414380074141206333353013425319635103247539902079504566381169 : Int) * 19829118067668831944028676619636752623965494773921 * 4452989789755735779934161 := rfl
  have hBridge15 : (q11EdgeS004G009082P01LogP2 * (q11EdgeS004G009082P01LogY ^ 2)) = N3.frac (490729414380074141206333353013425319635103247539902079504566381169) (88298860295190293688592984696877676364783345437582422222714846382959815281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88298860295190293688592984696877676364783345437582422222714846382959815281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88298860295190293688592984696877676364783345437582422222714846382959815281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (490729414380074141206333353013425319635103247539902079504566381169 : Int) * 88298860295190293688592984696877676364783345437582422222714846382959815281 = (490729414380074141206333353013425319635103247539902079504566381169 : Int) * 88298860295190293688592984696877676364783345437582422222714846382959815281 := rfl
  have hBridge19 : (q11EdgeS004G009082P01LogP2 * (q11EdgeS004G009082P01LogY ^ 2)) = q11EdgeS004G009082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P01LogY ^ 2) 2 q11EdgeS004G009082P01LogP2 q11EdgeS004G009082P01LogP3 q11EdgeS004G009082P01LogP2_exact hBridge19
theorem q11EdgeS004G009082P01LogP4_exact : (q11EdgeS004G009082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P01LogP4 := by
  have hBridge1 : q11EdgeS004G009082P01LogP4 = N3.frac (3870699477957873295060179209624665992071399510843130046301022298715122351729589038904641) (393193923341550511659698864818432415680686517223483639764735717294531390095704157648034762901714241) := rfl
  have hBridge2 : q11EdgeS004G009082P01LogP3 = N3.frac (490729414380074141206333353013425319635103247539902079504566381169) (88298860295190293688592984696877676364783345437582422222714846382959815281) := rfl
  have hBridge3 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hInt4 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88812415433 : Int) * (-88812415433 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 2110210840119 * 2110210840119 := rfl
  have hBridge8 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P01LogY ^ 2) = (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) := pow_two q11EdgeS004G009082P01LogY
  have hBridge10 : (q11EdgeS004G009082P01LogY ^ 2) = N3.frac (7887645135043776577489) (4452989789755735779934161) := hBridge9.trans hBridge8
  have hInt11 : (88298860295190293688592984696877676364783345437582422222714846382959815281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (393193923341550511659698864818432415680686517223483639764735717294531390095704157648034762901714241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (490729414380074141206333353013425319635103247539902079504566381169 : Int) * (7887645135043776577489 : Int) * (393193923341550511659698864818432415680686517223483639764735717294531390095704157648034762901714241 : Int) = (3870699477957873295060179209624665992071399510843130046301022298715122351729589038904641 : Int) * 88298860295190293688592984696877676364783345437582422222714846382959815281 * 4452989789755735779934161 := rfl
  have hBridge15 : (q11EdgeS004G009082P01LogP3 * (q11EdgeS004G009082P01LogY ^ 2)) = N3.frac (3870699477957873295060179209624665992071399510843130046301022298715122351729589038904641) (393193923341550511659698864818432415680686517223483639764735717294531390095704157648034762901714241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (393193923341550511659698864818432415680686517223483639764735717294531390095704157648034762901714241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (393193923341550511659698864818432415680686517223483639764735717294531390095704157648034762901714241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3870699477957873295060179209624665992071399510843130046301022298715122351729589038904641 : Int) * 393193923341550511659698864818432415680686517223483639764735717294531390095704157648034762901714241 = (3870699477957873295060179209624665992071399510843130046301022298715122351729589038904641 : Int) * 393193923341550511659698864818432415680686517223483639764735717294531390095704157648034762901714241 := rfl
  have hBridge19 : (q11EdgeS004G009082P01LogP3 * (q11EdgeS004G009082P01LogY ^ 2)) = q11EdgeS004G009082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P01LogY ^ 2) 3 q11EdgeS004G009082P01LogP3 q11EdgeS004G009082P01LogP4 q11EdgeS004G009082P01LogP3_exact hBridge19
theorem q11EdgeS004G009082P01LogP5_exact : (q11EdgeS004G009082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P01LogP5 := by
  have hBridge1 : q11EdgeS004G009082P01LogP5 = N3.frac (30530703906530905006361296762802987584450283889750851138185684258182052429029271277032123580307269052418226449) (1750888526033923904170263875471028158044210212187092363094294634603503610081118081709051659155238976742138263504557016086801) := rfl
  have hBridge2 : q11EdgeS004G009082P01LogP4 = N3.frac (3870699477957873295060179209624665992071399510843130046301022298715122351729589038904641) (393193923341550511659698864818432415680686517223483639764735717294531390095704157648034762901714241) := rfl
  have hBridge3 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hInt4 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88812415433 : Int) * (-88812415433 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 2110210840119 * 2110210840119 := rfl
  have hBridge8 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P01LogY ^ 2) = (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) := pow_two q11EdgeS004G009082P01LogY
  have hBridge10 : (q11EdgeS004G009082P01LogY ^ 2) = N3.frac (7887645135043776577489) (4452989789755735779934161) := hBridge9.trans hBridge8
  have hInt11 : (393193923341550511659698864818432415680686517223483639764735717294531390095704157648034762901714241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1750888526033923904170263875471028158044210212187092363094294634603503610081118081709051659155238976742138263504557016086801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3870699477957873295060179209624665992071399510843130046301022298715122351729589038904641 : Int) * (7887645135043776577489 : Int) * (1750888526033923904170263875471028158044210212187092363094294634603503610081118081709051659155238976742138263504557016086801 : Int) = (30530703906530905006361296762802987584450283889750851138185684258182052429029271277032123580307269052418226449 : Int) * 393193923341550511659698864818432415680686517223483639764735717294531390095704157648034762901714241 * 4452989789755735779934161 := rfl
  have hBridge15 : (q11EdgeS004G009082P01LogP4 * (q11EdgeS004G009082P01LogY ^ 2)) = N3.frac (30530703906530905006361296762802987584450283889750851138185684258182052429029271277032123580307269052418226449) (1750888526033923904170263875471028158044210212187092363094294634603503610081118081709051659155238976742138263504557016086801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1750888526033923904170263875471028158044210212187092363094294634603503610081118081709051659155238976742138263504557016086801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1750888526033923904170263875471028158044210212187092363094294634603503610081118081709051659155238976742138263504557016086801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30530703906530905006361296762802987584450283889750851138185684258182052429029271277032123580307269052418226449 : Int) * 1750888526033923904170263875471028158044210212187092363094294634603503610081118081709051659155238976742138263504557016086801 = (30530703906530905006361296762802987584450283889750851138185684258182052429029271277032123580307269052418226449 : Int) * 1750888526033923904170263875471028158044210212187092363094294634603503610081118081709051659155238976742138263504557016086801 := rfl
  have hBridge19 : (q11EdgeS004G009082P01LogP4 * (q11EdgeS004G009082P01LogY ^ 2)) = q11EdgeS004G009082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P01LogY ^ 2) 4 q11EdgeS004G009082P01LogP4 q11EdgeS004G009082P01LogP5 q11EdgeS004G009082P01LogP4_exact hBridge19
theorem q11EdgeS004G009082P01LogP6_exact : (q11EdgeS004G009082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P01LogP6 := by
  have hBridge1 : q11EdgeS004G009082P01LogP6 = N3.frac (240815358137810517325930791639598507329622053211193570126387251633450239239946458461306127364037611290298229113886333707980597806561) (7796688729429532918673220593421268059910600614563013106752479448841811634453984806603484269660150684597886590399483688050569879650943572057641108961) := rfl
  have hBridge2 : q11EdgeS004G009082P01LogP5 = N3.frac (30530703906530905006361296762802987584450283889750851138185684258182052429029271277032123580307269052418226449) (1750888526033923904170263875471028158044210212187092363094294634603503610081118081709051659155238976742138263504557016086801) := rfl
  have hBridge3 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hInt4 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88812415433 : Int) * (-88812415433 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 2110210840119 * 2110210840119 := rfl
  have hBridge8 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P01LogY ^ 2) = (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) := pow_two q11EdgeS004G009082P01LogY
  have hBridge10 : (q11EdgeS004G009082P01LogY ^ 2) = N3.frac (7887645135043776577489) (4452989789755735779934161) := hBridge9.trans hBridge8
  have hInt11 : (1750888526033923904170263875471028158044210212187092363094294634603503610081118081709051659155238976742138263504557016086801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7796688729429532918673220593421268059910600614563013106752479448841811634453984806603484269660150684597886590399483688050569879650943572057641108961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30530703906530905006361296762802987584450283889750851138185684258182052429029271277032123580307269052418226449 : Int) * (7887645135043776577489 : Int) * (7796688729429532918673220593421268059910600614563013106752479448841811634453984806603484269660150684597886590399483688050569879650943572057641108961 : Int) = (240815358137810517325930791639598507329622053211193570126387251633450239239946458461306127364037611290298229113886333707980597806561 : Int) * 1750888526033923904170263875471028158044210212187092363094294634603503610081118081709051659155238976742138263504557016086801 * 4452989789755735779934161 := rfl
  have hBridge15 : (q11EdgeS004G009082P01LogP5 * (q11EdgeS004G009082P01LogY ^ 2)) = N3.frac (240815358137810517325930791639598507329622053211193570126387251633450239239946458461306127364037611290298229113886333707980597806561) (7796688729429532918673220593421268059910600614563013106752479448841811634453984806603484269660150684597886590399483688050569879650943572057641108961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7796688729429532918673220593421268059910600614563013106752479448841811634453984806603484269660150684597886590399483688050569879650943572057641108961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7796688729429532918673220593421268059910600614563013106752479448841811634453984806603484269660150684597886590399483688050569879650943572057641108961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240815358137810517325930791639598507329622053211193570126387251633450239239946458461306127364037611290298229113886333707980597806561 : Int) * 7796688729429532918673220593421268059910600614563013106752479448841811634453984806603484269660150684597886590399483688050569879650943572057641108961 = (240815358137810517325930791639598507329622053211193570126387251633450239239946458461306127364037611290298229113886333707980597806561 : Int) * 7796688729429532918673220593421268059910600614563013106752479448841811634453984806603484269660150684597886590399483688050569879650943572057641108961 := rfl
  have hBridge19 : (q11EdgeS004G009082P01LogP5 * (q11EdgeS004G009082P01LogY ^ 2)) = q11EdgeS004G009082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P01LogY ^ 2) 5 q11EdgeS004G009082P01LogP5 q11EdgeS004G009082P01LogP6 q11EdgeS004G009082P01LogP5_exact hBridge19
def q11EdgeS004G009082P01LogPositive : QI := ⟨((1431641803841 : Rat) / 1099511627776), ((1431641803843 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082P01LogPositive_exact : logPos q11EdgeS004G009082P01LogArgument q11EdgeS004G009082P01LogK = q11EdgeS004G009082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082P01LogArgument q11EdgeS004G009082P01LogK q11EdgeS004G009082P01LogDown q11EdgeS004G009082P01LogUp q11EdgeS004G009082P01LogY q11EdgeS004G009082P01LogH0 q11EdgeS004G009082P01LogP6 q11EdgeS004G009082P01LogPositive
    q11EdgeS004G009082P01LogDown_exact q11EdgeS004G009082P01LogUp_exact q11EdgeS004G009082P01LogY_exact q11EdgeS004G009082P01LogH0_exact q11EdgeS004G009082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P01LogDown = N3.frac (1010699212343) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082P01LogUp = N3.frac (126337401543) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G009082P01LogY = N3.frac (-88812415433) (2110210840119) := rfl
  have hBridge7 : q11EdgeS004G009082P01LogH0 = N3.frac (10706198662540121314918137398644130716766769236452215002827486885040214300502638509561981228779855460375457947157835295653684) (10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895) := rfl
  have hBridge8 : q11EdgeS004G009082P01LogP6 = N3.frac (240815358137810517325930791639598507329622053211193570126387251633450239239946458461306127364037611290298229113886333707980597806561) (7796688729429532918673220593421268059910600614563013106752479448841811634453984806603484269660150684597886590399483688050569879650943572057641108961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1010699212343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010699212342 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2110210840119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2110210840118 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-88812415433 : Int) * 1 < (0 : Int) * 2110210840119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88812415432 rfl
  have hBridge16 : q11EdgeS004G009082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G009082P01LogY) = N3.frac (88812415433) (2110210840119) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-88812415433) (2110210840119))
  have hInt18 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22578990790135781007803188212795547993634976298797109837368702880181171275772989685757275266066791371368697974023598688397836386893812505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-88812415433 : Int) * (10706198662540121314918137398644130716766769236452215002827486885040214300502638509561981228779855460375457947157835295653684 : Int) * (22578990790135781007803188212795547993634976298797109837368702880181171275772989685757275266066791371368697974023598688397836386893812505 : Int) = (-950843363325742229250727839034956468144646367997038325884150034865550625367587832023842619752944338848558641360603029898585362704905172 : Int) * 2110210840119 * 10699874325762868303262723683434060965825729074476675552242911655910299839384610499333093472615349302313067165861181764974895 := rfl
  have hBridge22 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogH0) = N3.frac (-950843363325742229250727839034956468144646367997038325884150034865550625367587832023842619752944338848558641360603029898585362704905172) (22578990790135781007803188212795547993634976298797109837368702880181171275772989685757275266066791371368697974023598688397836386893812505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22578990790135781007803188212795547993634976298797109837368702880181171275772989685757275266066791371368697974023598688397836386893812505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22578990790135781007803188212795547993634976298797109837368702880181171275772989685757275266066791371368697974023598688397836386893812505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-950843363325742229250727839034956468144646367997038325884150034865550625367587832023842619752944338848558641360603029898585362704905172 : Int) * (22578990790135781007803188212795547993634976298797109837368702880181171275772989685757275266066791371368697974023598688397836386893812505 : Int) = (-1901686726651484458501455678069912936289292735994076651768300069731101250735175664047685239505888677697117282721206059797170725409810344 : Int) * 1 * 22578990790135781007803188212795547993634976298797109837368702880181171275772989685757275266066791371368697974023598688397836386893812505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogH0)) = N3.frac (-1901686726651484458501455678069912936289292735994076651768300069731101250735175664047685239505888677697117282721206059797170725409810344) (22578990790135781007803188212795547993634976298797109837368702880181171275772989685757275266066791371368697974023598688397836386893812505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7796688729429532918673220593421268059910600614563013106752479448841811634453984806603484269660150684597886590399483688050569879650943572057641108961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16452657073875833339923182931270905797186249746890893594064157889526761410675091804590000279592147718761439255618778913185029587094934357662817658033982629206359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88812415433 : Int) * (240815358137810517325930791639598507329622053211193570126387251633450239239946458461306127364037611290298229113886333707980597806561 : Int) * (16452657073875833339923182931270905797186249746890893594064157889526761410675091804590000279592147718761439255618778913185029587094934357662817658033982629206359 : Int) = (21387393629581904929787209730502585846285089256670955035843122907505090486511363037542597739243317558150937486526688538414444159899984105055913 : Int) * 2110210840119 * 7796688729429532918673220593421268059910600614563013106752479448841811634453984806603484269660150684597886590399483688050569879650943572057641108961 := rfl
  have hBridge32 : ((-q11EdgeS004G009082P01LogY) * q11EdgeS004G009082P01LogP6) = N3.frac (21387393629581904929787209730502585846285089256670955035843122907505090486511363037542597739243317558150937486526688538414444159899984105055913) (16452657073875833339923182931270905797186249746890893594064157889526761410675091804590000279592147718761439255618778913185029587094934357662817658033982629206359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2110210840119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-88812415433 : Int) * (-88812415433 : Int) * (4452989789755735779934161 : Int) = (7887645135043776577489 : Int) * 2110210840119 * 2110210840119 := rfl
  have hBridge37 : (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) = N3.frac (7887645135043776577489) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G009082P01LogY ^ 2) = (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogY) := pow_two q11EdgeS004G009082P01LogY
  have hBridge39 : (q11EdgeS004G009082P01LogY ^ 2) = N3.frac (7887645135043776577489) (4452989789755735779934161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4452989789755735779934161 - (7887645135043776577489 : Int) * 1) * (4452989789755735779934161 : Int) = (4445102144620692003356672 : Int) * 1 * 4452989789755735779934161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G009082P01LogY ^ 2)) = N3.frac (4445102144620692003356672) (4452989789755735779934161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16452657073875833339923182931270905797186249746890893594064157889526761410675091804590000279592147718761439255618778913185029587094934357662817658033982629206359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4452989789755735779934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (16423514244753285802287543874942098669604849498755003699736602221433422194881036311755930627322486013707041057734100927429152457849691517634660459388905212346368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4445102144620692003356672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (21387393629581904929787209730502585846285089256670955035843122907505090486511363037542597739243317558150937486526688538414444159899984105055913 : Int) * 4452989789755735779934161 * (16423514244753285802287543874942098669604849498755003699736602221433422194881036311755930627322486013707041057734100927429152457849691517634660459388905212346368 : Int) = (21387393629581904929787209730502585846285089256670955035843122907505090486511363037542597739243317558150937486526688538414444159899984105055913 : Int) * 16452657073875833339923182931270905797186249746890893594064157889526761410675091804590000279592147718761439255618778913185029587094934357662817658033982629206359 * (4445102144620692003356672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G009082P01LogY) * q11EdgeS004G009082P01LogP6) / ((1 : Rat) - (q11EdgeS004G009082P01LogY ^ 2))) = N3.frac (21387393629581904929787209730502585846285089256670955035843122907505090486511363037542597739243317558150937486526688538414444159899984105055913) (16423514244753285802287543874942098669604849498755003699736602221433422194881036311755930627322486013707041057734100927429152457849691517634660459388905212346368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16423514244753285802287543874942098669604849498755003699736602221433422194881036311755930627322486013707041057734100927429152457849691517634660459388905212346368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8211757122376642901143771937471049334802424749377501849868301110716711097440518155877965313661243006853520528867050463714576228924845758817330229694452606173184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (21387393629581904929787209730502585846285089256670955035843122907505090486511363037542597739243317558150937486526688538414444159899984105055913 : Int) * (8211757122376642901143771937471049334802424749377501849868301110716711097440518155877965313661243006853520528867050463714576228924845758817330229694452606173184 : Int) = (21387393629581904929787209730502585846285089256670955035843122907505090486511363037542597739243317558150937486526688538414444159899984105055913 : Int) * 1 * 16423514244753285802287543874942098669604849498755003699736602221433422194881036311755930627322486013707041057734100927429152457849691517634660459388905212346368 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G009082P01LogY) * q11EdgeS004G009082P01LogP6) / ((1 : Rat) - (q11EdgeS004G009082P01LogY ^ 2)))) = N3.frac (21387393629581904929787209730502585846285089256670955035843122907505090486511363037542597739243317558150937486526688538414444159899984105055913) (8211757122376642901143771937471049334802424749377501849868301110716711097440518155877965313661243006853520528867050463714576228924845758817330229694452606173184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G009082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G009082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G009082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G009082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((126337401543 : Int) * 1099511627776 - (1010699212343 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G009082P01LogUp - q11EdgeS004G009082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1010699212343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1010699212343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1010699212343 : Int) = (1 : Int) * 1099511627776 * (1010699212343 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G009082P01LogUp - q11EdgeS004G009082P01LogDown) / q11EdgeS004G009082P01LogDown) = N3.frac (1) (1010699212343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22578990790135781007803188212795547993634976298797109837368702880181171275772989685757275266066791371368697974023598688397836386893812505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8211757122376642901143771937471049334802424749377501849868301110716711097440518155877965313661243006853520528867050463714576228924845758817330229694452606173184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1901686726651484458501455678069912936289292735994076651768300069731101250735175664047685239505888677697117282721206059797170725409810344 : Int) * 8211757122376642901143771937471049334802424749377501849868301110716711097440518155877965313661243006853520528867050463714576228924845758817330229694452606173184 - (21387393629581904929787209730502585846285089256670955035843122907505090486511363037542597739243317558150937486526688538414444159899984105055913 : Int) * 22578990790135781007803188212795547993634976298797109837368702880181171275772989685757275266066791371368697974023598688397836386893812505) * (451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120 : Int) = (-38039362861658478807559856113072665381852511483504294149583760390632686864196539186253316330262206102911863665877660806271222872730111742873423655082936859643471 : Int) * 22578990790135781007803188212795547993634976298797109837368702880181171275772989685757275266066791371368697974023598688397836386893812505 * 8211757122376642901143771937471049334802424749377501849868301110716711097440518155877965313661243006853520528867050463714576228924845758817330229694452606173184 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P01LogY) * q11EdgeS004G009082P01LogP6) / ((1 : Rat) - (q11EdgeS004G009082P01LogY ^ 2))))) = N3.frac (-38039362861658478807559856113072665381852511483504294149583760390632686864196539186253316330262206102911863665877660806271222872730111742873423655082936859643471) (451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G009082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (43072380230971847492495294242945453015721641656471500562930732830945883785174226624802407479416691339201319607514169264249963053785945580954853308982362112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38039362861658478807559856113072665381852511483504294149583760390632686864196539186253316330262206102911863665877660806271222872730111742873423655082936859643471 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120) * (43072380230971847492495294242945453015721641656471500562930732830945883785174226624802407479416691339201319607514169264249963053785945580954853308982362112000000000000000000000 : Int) = (56083281496845979692647889034812159107677919773661410957245890213160897596212653641409507362653517611991173015746332957347182756817933737207116772658787442878326605496655608033 : Int) * 451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P01LogY) * q11EdgeS004G009082P01LogP6) / ((1 : Rat) - (q11EdgeS004G009082P01LogY ^ 2))))) + ((q11EdgeS004G009082P01LogK : Rat) * L2.lo)) = N3.frac (56083281496845979692647889034812159107677919773661410957245890213160897596212653641409507362653517611991173015746332957347182756817933737207116772658787442878326605496655608033) (43072380230971847492495294242945453015721641656471500562930732830945883785174226624802407479416691339201319607514169264249963053785945580954853308982362112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22578990790135781007803188212795547993634976298797109837368702880181171275772989685757275266066791371368697974023598688397836386893812505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8211757122376642901143771937471049334802424749377501849868301110716711097440518155877965313661243006853520528867050463714576228924845758817330229694452606173184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1901686726651484458501455678069912936289292735994076651768300069731101250735175664047685239505888677697117282721206059797170725409810344 : Int) * 8211757122376642901143771937471049334802424749377501849868301110716711097440518155877965313661243006853520528867050463714576228924845758817330229694452606173184 + (21387393629581904929787209730502585846285089256670955035843122907505090486511363037542597739243317558150937486526688538414444159899984105055913 : Int) * 22578990790135781007803188212795547993634976298797109837368702880181171275772989685757275266066791371368697974023598688397836386893812505) * (451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120 : Int) = (-38039362861658476454946556859063123105259441128219851058223942156827632921453019360693362814012271973226112349112729409668099354794372517284566066084685303493041 : Int) * 22578990790135781007803188212795547993634976298797109837368702880181171275772989685757275266066791371368697974023598688397836386893812505 * 8211757122376642901143771937471049334802424749377501849868301110716711097440518155877965313661243006853520528867050463714576228924845758817330229694452606173184 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P01LogY) * q11EdgeS004G009082P01LogP6) / ((1 : Rat) - (q11EdgeS004G009082P01LogY ^ 2))))) = N3.frac (-38039362861658476454946556859063123105259441128219851058223942156827632921453019360693362814012271973226112349112729409668099354794372517284566066084685303493041) (451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1010699212343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38039362861658476454946556859063123105259441128219851058223942156827632921453019360693362814012271973226112349112729409668099354794372517284566066084685303493041 : Int) * 1010699212343 + (1 : Int) * 451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120) * (451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120 : Int) = (-38039362861211610922436929769424009619124961201792435632029705537042741468996636776547557353335533245107615526111051617919596148348254210842423576687653608993201 : Int) * 451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120 * 1010699212343 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P01LogY) * q11EdgeS004G009082P01LogP6) / ((1 : Rat) - (q11EdgeS004G009082P01LogY ^ 2))))) + ((q11EdgeS004G009082P01LogUp - q11EdgeS004G009082P01LogDown) / q11EdgeS004G009082P01LogDown)) = N3.frac (-38039362861211610922436929769424009619124961201792435632029705537042741468996636776547557353335533245107615526111051617919596148348254210842423576687653608993201) (451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G009082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (43072380230971847492495294242945453015721641656471500562930732830945883785174226624802407479416691339201319607514169264249963053785945580954853308982362112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38039362861211610922436929769424009619124961201792435632029705537042741468996636776547557353335533245107615526111051617919596148348254210842423576687653608993201 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120) * (43072380230971847492495294242945453015721641656471500562930732830945883785174226624802407479416691339201319607514169264249963053785945580954853308982362112000000000000000000000 : Int) = (56083281496888596335220885138776972958257502483434824991553591474301861207690068300135684310976302975660647076212083262437659172695965761880540870061075525394059973918819551007 : Int) * 451646641730715359562907456560907713414133361215762601742756561089419110359228498573288092251368365376943629087687775504301692590866516734953162633194893339525120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P01LogY) * q11EdgeS004G009082P01LogP6) / ((1 : Rat) - (q11EdgeS004G009082P01LogY ^ 2))))) + ((q11EdgeS004G009082P01LogUp - q11EdgeS004G009082P01LogDown) / q11EdgeS004G009082P01LogDown)) + ((q11EdgeS004G009082P01LogK : Rat) * L2.hi)) = N3.frac (56083281496888596335220885138776972958257502483434824991553591474301861207690068300135684310976302975660647076212083262437659172695965761880540870061075525394059973918819551007) (43072380230971847492495294242945453015721641656471500562930732830945883785174226624802407479416691339201319607514169264249963053785945580954853308982362112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (43072380230971847492495294242945453015721641656471500562930732830945883785174226624802407479416691339201319607514169264249963053785945580954853308982362112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1431641803841 : Int) * 43072380230971847492495294242945453015721641656471500562930732830945883785174226624802407479416691339201319607514169264249963053785945580954853308982362112000000000000000000000 ≤ (56083281496845979692647889034812159107677919773661410957245890213160897596212653641409507362653517611991173015746332957347182756817933737207116772658787442878326605496655608033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22780981180404892102047746483408836459329135956109802527320565744237640320413485281803832914599819937750005998259991476929449653435092302718490672803032528596396512442851524608 rfl
  have hInt115 : (56083281496845979692647889034812159107677919773661410957245890213160897596212653641409507362653517611991173015746332957347182756817933737207116772658787442878326605496655608033 : Int) * 1099511627776 < ((1431641803841 : Int)+1) * 43072380230971847492495294242945453015721641656471500562930732830945883785174226624802407479416691339201319607514169264249963053785945580954853308982362112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20291399050566955390447547759536616556392505700361698035610167086708243464760741342998574564816871401451313609254177787320513400350853278236362636179329583403603487557148475391 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P01LogY) * q11EdgeS004G009082P01LogP6) / ((1 : Rat) - (q11EdgeS004G009082P01LogY ^ 2))))) + ((q11EdgeS004G009082P01LogK : Rat) * L2.lo))) = N3.frac (1431641803841) 1099511627776 := root129_rdn_cert (1431641803841 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (43072380230971847492495294242945453015721641656471500562930732830945883785174226624802407479416691339201319607514169264249963053785945580954853308982362112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1431641803843 : Int)-1) * 43072380230971847492495294242945453015721641656471500562930732830945883785174226624802407479416691339201319607514169264249963053785945580954853308982362112000000000000000000000 < (56083281496888596335220885138776972958257502483434824991553591474301861207690068300135684310976302975660647076212083262437659172695965761880540870061075525394059973918819551007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26566094995215971781211056520050809697398943290102024854218788362007584211381597768795393713674685263054053037944165190072810327782670864136980077580471460849390208120029970431 rfl
  have hInt119 : (56083281496888596335220885138776972958257502483434824991553591474301861207690068300135684310976302975660647076212083262437659172695965761880540870061075525394059973918819551007 : Int) * 1099511627776 ≤ (1431641803843 : Int) * 43072380230971847492495294242945453015721641656471500562930732830945883785174226624802407479416691339201319607514169264249963053785945580954853308982362112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16506285235755875711284237722894643318322698366369475708711944468938299573792628856007013765742006076147266569570004074177152726003274716817873231401890651150609791879970029568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P01LogY) * q11EdgeS004G009082P01LogP6) / ((1 : Rat) - (q11EdgeS004G009082P01LogY ^ 2))))) + ((q11EdgeS004G009082P01LogUp - q11EdgeS004G009082P01LogDown) / q11EdgeS004G009082P01LogDown)) + ((q11EdgeS004G009082P01LogK : Rat) * L2.hi))) = N3.frac (1431641803843) 1099511627776 := root129_rup_cert (1431641803843 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G009082P01LogPositive.lo = N3.frac (1431641803841) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G009082P01LogPositive.hi = N3.frac (1431641803843) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1431641803841 : Int) * 1099511627776 = (1431641803841 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P01LogY) * q11EdgeS004G009082P01LogP6) / ((1 : Rat) - (q11EdgeS004G009082P01LogY ^ 2))))) + ((q11EdgeS004G009082P01LogK : Rat) * L2.lo))) = q11EdgeS004G009082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1431641803843 : Int) * 1099511627776 = (1431641803843 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G009082P01LogY * q11EdgeS004G009082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P01LogY) * q11EdgeS004G009082P01LogP6) / ((1 : Rat) - (q11EdgeS004G009082P01LogY ^ 2))))) + ((q11EdgeS004G009082P01LogUp - q11EdgeS004G009082P01LogDown) / q11EdgeS004G009082P01LogDown)) + ((q11EdgeS004G009082P01LogK : Rat) * L2.hi))) = q11EdgeS004G009082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G009082P01LogValue : QI := ⟨((1431641803841 : Rat) / 1099511627776), ((1431641803843 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082P01LogValue_exact : logI q11EdgeS004G009082P01LogArgument = q11EdgeS004G009082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082P01LogArgument q11EdgeS004G009082P01LogK q11EdgeS004G009082P01LogPositive q11EdgeS004G009082P01LogValue q11EdgeS004G009082P01LogK_exact q11EdgeS004G009082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P01LogArgument = N3.frac (6766956183326353086754322015078704172609) (1840395964831458910247283177216006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1840395964831458910247283177216006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1840395964831458910247283177216006249999 rfl
  have hInt7 : (0 : Int) * 1840395964831458910247283177216006250000 < (6766956183326353086754322015078704172609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6766956183326353086754322015078704172608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P01LogPositive.lo = N3.frac (1431641803841) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G009082P01LogPositive.hi = N3.frac (1431641803843) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G009082P01LogValue.lo = N3.frac (1431641803841) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G009082P01LogValue.hi = N3.frac (1431641803843) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1431641803841 : Int) * 1099511627776 = (1431641803841 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G009082P01LogPositive.lo = q11EdgeS004G009082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1431641803843 : Int) * 1099511627776 = (1431641803843 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G009082P01LogPositive.hi = q11EdgeS004G009082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082P01AtanMagnitude : Rat := ((77336193412407591647 : Rat) / 28036928715625000000)
def q11EdgeS004G009082P01AtanReduced : Rat := ((28036928715625000000 : Rat) / 77336193412407591647)
def q11EdgeS004G009082P01AtanRatio : Rat := ((34811521450092408353 : Rat) / 337381702365255366588)
def q11EdgeS004G009082P01AtanDown : Rat := ((56724582789 : Rat) / 549755813888)
def q11EdgeS004G009082P01AtanUp : Rat := ((113449165579 : Rat) / 1099511627776)
def q11EdgeS004G009082P01AtanIndex : Nat := 1
theorem q11EdgeS004G009082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082P01AtanArgument = q11EdgeS004G009082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082P01AtanArgument = N3.frac (77336193412407591647) (28036928715625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (28036928715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28036928715624999999 rfl
  have hInt5 : (0 : Int) * 28036928715625000000 ≤ (77336193412407591647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77336193412407591647 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082P01AtanMagnitude = N3.frac (77336193412407591647) (28036928715625000000) := rfl
  have hInt8 : (28036928715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28036928715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (77336193412407591647 : Int) * 28036928715625000000 = (77336193412407591647 : Int) * 28036928715625000000 := rfl
  have hBridge11 : q11EdgeS004G009082P01AtanArgument = q11EdgeS004G009082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082P01AtanMagnitude = q11EdgeS004G009082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G009082P01AtanMagnitude = N3.frac (77336193412407591647) (28036928715625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (28036928715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28036928715624999999 rfl
  have hInt5 : (1 : Int) * 28036928715625000000 < (77336193412407591647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49299264696782591646 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (28036928715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77336193412407591647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (77336193412407591647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 28036928715625000000 * (77336193412407591647 : Int) = (28036928715625000000 : Int) * 1 * (77336193412407591647 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082P01AtanMagnitude) = N3.frac (28036928715625000000) (77336193412407591647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082P01AtanReduced = N3.frac (28036928715625000000) (77336193412407591647) := rfl
  have hInt14 : (77336193412407591647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (77336193412407591647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (28036928715625000000 : Int) * 77336193412407591647 = (28036928715625000000 : Int) * 77336193412407591647 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082P01AtanMagnitude) = q11EdgeS004G009082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082P01AtanIndex_exact : atIdx q11EdgeS004G009082P01AtanReduced = q11EdgeS004G009082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G009082P01AtanReduced = N3.frac (28036928715625000000) (77336193412407591647) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (77336193412407591647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77336193412407591646 rfl
  have hInt12 : (1 : Int) * 77336193412407591647 ≤ (28036928715625000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146959236312592408353 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (77336193412407591647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77336193412407591646 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (28036928715625000000 : Int) * 8 < (3 : Int) * 77336193412407591647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7713150512222774940 rfl
  have hBridge25 : q11EdgeS004G009082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G009082P01AtanIndex]
theorem q11EdgeS004G009082P01AtanRatio_exact : (q11EdgeS004G009082P01AtanReduced - (q11EdgeS004G009082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082P01AtanReduced * ((q11EdgeS004G009082P01AtanIndex : Rat) / 4)) = q11EdgeS004G009082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G009082P01AtanReduced = N3.frac (28036928715625000000) (77336193412407591647) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G009082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G009082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G009082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (77336193412407591647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309344773649630366588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((28036928715625000000 : Int) * 4 - (1 : Int) * 77336193412407591647) * (309344773649630366588 : Int) = (34811521450092408353 : Int) * 77336193412407591647 * 4 := rfl
  have hBridge16 : (q11EdgeS004G009082P01AtanReduced - ((q11EdgeS004G009082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (34811521450092408353) (309344773649630366588) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (77336193412407591647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77336193412407591647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28036928715625000000 : Int) * (1 : Int) * (77336193412407591647 : Int) = (7009232178906250000 : Int) * 77336193412407591647 * 4 := rfl
  have hBridge22 : (q11EdgeS004G009082P01AtanReduced * ((q11EdgeS004G009082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (7009232178906250000) (77336193412407591647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77336193412407591647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77336193412407591647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 77336193412407591647 + (7009232178906250000 : Int) * 1) * (77336193412407591647 : Int) = (84345425591313841647 : Int) * 1 * 77336193412407591647 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082P01AtanReduced * ((q11EdgeS004G009082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (84345425591313841647) (77336193412407591647) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (309344773649630366588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77336193412407591647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (337381702365255366588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84345425591313841647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34811521450092408353 : Int) * 77336193412407591647 * (337381702365255366588 : Int) = (34811521450092408353 : Int) * 309344773649630366588 * (84345425591313841647 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082P01AtanReduced - ((q11EdgeS004G009082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P01AtanReduced * ((q11EdgeS004G009082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34811521450092408353) (337381702365255366588) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082P01AtanRatio = N3.frac (34811521450092408353) (337381702365255366588) := rfl
  have hInt35 : (337381702365255366588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (337381702365255366588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34811521450092408353 : Int) * 337381702365255366588 = (34811521450092408353 : Int) * 337381702365255366588 := rfl
  have hBridge38 : ((q11EdgeS004G009082P01AtanReduced - ((q11EdgeS004G009082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P01AtanReduced * ((q11EdgeS004G009082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082P01AtanDown_exact : rdn q11EdgeS004G009082P01AtanRatio = q11EdgeS004G009082P01AtanDown := by
  have hBridge1 : q11EdgeS004G009082P01AtanRatio = N3.frac (34811521450092408353) (337381702365255366588) := rfl
  have hInt2 : 0 < (337381702365255366588 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (113449165578 : Int) * 337381702365255366588 ≤ (34811521450092408353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326873535532028305064 rfl
  have hInt4 : (34811521450092408353 : Int) * 1099511627776 < ((113449165578 : Int)+1) * 337381702365255366588 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10508166833227061523 rfl
  have hBridge5 : (rdn q11EdgeS004G009082P01AtanRatio) = N3.frac (113449165578) 1099511627776 := root129_rdn_cert (113449165578 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113449165578 : Int) * 549755813888 = (56724582789 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082P01AtanRatio) = q11EdgeS004G009082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082P01AtanUp_exact : rup q11EdgeS004G009082P01AtanRatio = q11EdgeS004G009082P01AtanUp := by
  have hBridge1 : q11EdgeS004G009082P01AtanRatio = N3.frac (34811521450092408353) (337381702365255366588) := rfl
  have hInt2 : 0 < (337381702365255366588 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((113449165579 : Int)-1) * 337381702365255366588 < (34811521450092408353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326873535532028305063 rfl
  have hInt4 : (34811521450092408353 : Int) * 1099511627776 ≤ (113449165579 : Int) * 337381702365255366588 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10508166833227061524 rfl
  have hBridge5 : (rup q11EdgeS004G009082P01AtanRatio) = N3.frac (113449165579) 1099511627776 := root129_rup_cert (113449165579 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P01AtanUp = N3.frac (113449165579) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113449165579 : Int) * 1099511627776 = (113449165579 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082P01AtanRatio) = q11EdgeS004G009082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082P01AtanH0 : Rat := ((138205980963085878819593183800051099502527716258106415838119096117989186917940375903258351736992494477281734844455238179 : Rat) / (55 * 2 ^ 390))
def q11EdgeS004G009082P01AtanH1 : Rat := ((455994170718916293410082899041469452608365883345202118080570476742980481668040709767137671023663 : Rat) / (165 * 2 ^ 312))
def q11EdgeS004G009082P01AtanH2 : Rat := ((301386462035899797482312071975002677448352424437568503811211293681851859 : Rat) / (55 * 2 ^ 234))
def q11EdgeS004G009082P01AtanH3 : Rat := ((996534712443815955390494256843314214135194604311 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G009082P01AtanH4 : Rat := ((3295586899306955195275295 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G009082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P01AtanP1 : Rat := ((3217678292586115018521 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G009082P01AtanP2 : Rat := ((10353453594579896407763930107199872173027441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G009082P01AtanP3 : Rat := ((33314082884577416176214288174793078859302467420153583098356234761 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G009082P01AtanP4 : Rat := ((107194001335119377930558583187644153950655348380828106886703273919683085313599339008481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G009082P01AtanP5 : Rat := ((344915811191460653673575829480674099424631326169833683349117601165911472175218993328168817270581199091076601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G009082P01AtanP6 : Rat := ((1109828118440493938162263700640789347229649145915678133344486423934324946528329468885966491874634456304248674120546242360944727121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G009082P01AtanH6_exact : hsum (-q11EdgeS004G009082P01AtanDown ^ 2) 6 0 = q11EdgeS004G009082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56724582789 : Int) * (56724582789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3217678292586115018521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01AtanDown ^ 2) = (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) := pow_two q11EdgeS004G009082P01AtanDown
  have hBridge8 : (q11EdgeS004G009082P01AtanDown ^ 2) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P01AtanDown ^ 2)) = N3.frac (-3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082P01AtanH5_exact : hsum (-q11EdgeS004G009082P01AtanDown ^ 2) 5 1 = q11EdgeS004G009082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56724582789 : Int) * (56724582789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3217678292586115018521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01AtanDown ^ 2) = (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) := pow_two q11EdgeS004G009082P01AtanDown
  have hBridge8 : (q11EdgeS004G009082P01AtanDown ^ 2) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P01AtanDown ^ 2)) = N3.frac (-3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3217678292586115018521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH6)) = q11EdgeS004G009082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P01AtanDown ^ 2) 5 0 q11EdgeS004G009082P01AtanH6 q11EdgeS004G009082P01AtanH5 q11EdgeS004G009082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4c9479792b2f6fd9 : q11EdgeS004G009082P01AtanH4 = N3.frac (3295586899306955195275295) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P01AtanH4_exact : hsum (-q11EdgeS004G009082P01AtanDown ^ 2) 4 2 = q11EdgeS004G009082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56724582789 : Int) * (56724582789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3217678292586115018521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01AtanDown ^ 2) = (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) := pow_two q11EdgeS004G009082P01AtanDown
  have hBridge8 : (q11EdgeS004G009082P01AtanDown ^ 2) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P01AtanDown ^ 2)) = N3.frac (-3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P01AtanH4 = N3.frac (3295586899306955195275295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4c9479792b2f6fd9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3217678292586115018521 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3217678292586115018521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH5) = N3.frac (-3217678292586115018521) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3217678292586115018521 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295586899306955195275295 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH5)) = N3.frac (3295586899306955195275295) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295586899306955195275295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295586899306955195275295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH5)) = q11EdgeS004G009082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P01AtanDown ^ 2) 4 1 q11EdgeS004G009082P01AtanH5 q11EdgeS004G009082P01AtanH4 q11EdgeS004G009082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0699cdcf83c3a05c : q11EdgeS004G009082P01AtanH3 = N3.frac (996534712443815955390494256843314214135194604311) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P01AtanH3_exact : hsum (-q11EdgeS004G009082P01AtanDown ^ 2) 3 3 = q11EdgeS004G009082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56724582789 : Int) * (56724582789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3217678292586115018521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01AtanDown ^ 2) = (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) := pow_two q11EdgeS004G009082P01AtanDown
  have hBridge8 : (q11EdgeS004G009082P01AtanDown ^ 2) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P01AtanDown ^ 2)) = N3.frac (-3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P01AtanH3 = N3.frac (996534712443815955390494256843314214135194604311) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0699cdcf83c3a05c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P01AtanH4 = N3.frac (3295586899306955195275295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4c9479792b2f6fd9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3217678292586115018521 : Int) * (3295586899306955195275295 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1178237603025685839219866521304337411179859855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH4) = N3.frac (-1178237603025685839219866521304337411179859855) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1178237603025685839219866521304337411179859855 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (996534712443815955390494256843314214135194604311 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH4)) = N3.frac (996534712443815955390494256843314214135194604311) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (996534712443815955390494256843314214135194604311 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (996534712443815955390494256843314214135194604311 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH4)) = q11EdgeS004G009082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P01AtanDown ^ 2) 3 2 q11EdgeS004G009082P01AtanH4 q11EdgeS004G009082P01AtanH3 q11EdgeS004G009082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7fa75646d379ef31 : q11EdgeS004G009082P01AtanH2 = N3.frac (301386462035899797482312071975002677448352424437568503811211293681851859) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P01AtanH2_exact : hsum (-q11EdgeS004G009082P01AtanDown ^ 2) 2 4 = q11EdgeS004G009082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56724582789 : Int) * (56724582789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3217678292586115018521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01AtanDown ^ 2) = (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) := pow_two q11EdgeS004G009082P01AtanDown
  have hBridge8 : (q11EdgeS004G009082P01AtanDown ^ 2) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P01AtanDown ^ 2)) = N3.frac (-3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P01AtanH2 = N3.frac (301386462035899797482312071975002677448352424437568503811211293681851859) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7fa75646d379ef31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P01AtanH3 = N3.frac (996534712443815955390494256843314214135194604311) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0699cdcf83c3a05c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3217678292586115018521 : Int) * (996534712443815955390494256843314214135194604311 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-458075444577001832963437193037288491899274067585700923187954433063433 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH3) = N3.frac (-458075444577001832963437193037288491899274067585700923187954433063433) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-458075444577001832963437193037288491899274067585700923187954433063433 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (301386462035899797482312071975002677448352424437568503811211293681851859 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH3)) = N3.frac (301386462035899797482312071975002677448352424437568503811211293681851859) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (301386462035899797482312071975002677448352424437568503811211293681851859 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (301386462035899797482312071975002677448352424437568503811211293681851859 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH3)) = q11EdgeS004G009082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P01AtanDown ^ 2) 2 3 q11EdgeS004G009082P01AtanH3 q11EdgeS004G009082P01AtanH2 q11EdgeS004G009082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_07e1715e9a05f6d2 : q11EdgeS004G009082P01AtanH1 = N3.frac (455994170718916293410082899041469452608365883345202118080570476742980481668040709767137671023663) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P01AtanH1_exact : hsum (-q11EdgeS004G009082P01AtanDown ^ 2) 1 5 = q11EdgeS004G009082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56724582789 : Int) * (56724582789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3217678292586115018521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01AtanDown ^ 2) = (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) := pow_two q11EdgeS004G009082P01AtanDown
  have hBridge8 : (q11EdgeS004G009082P01AtanDown ^ 2) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P01AtanDown ^ 2)) = N3.frac (-3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P01AtanH1 = N3.frac (455994170718916293410082899041469452608365883345202118080570476742980481668040709767137671023663) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07e1715e9a05f6d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P01AtanH2 = N3.frac (301386462035899797482312071975002677448352424437568503811211293681851859) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7fa75646d379ef31
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-3217678292586115018521 : Int) * (301386462035899797482312071975002677448352424437568503811211293681851859 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-969764676572244034824181881131753171102972126620000154246414562524845847547927800619363280539 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH2) = N3.frac (-969764676572244034824181881131753171102972126620000154246414562524845847547927800619363280539) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-969764676572244034824181881131753171102972126620000154246414562524845847547927800619363280539 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (455994170718916293410082899041469452608365883345202118080570476742980481668040709767137671023663 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH2)) = N3.frac (455994170718916293410082899041469452608365883345202118080570476742980481668040709767137671023663) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (455994170718916293410082899041469452608365883345202118080570476742980481668040709767137671023663 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (455994170718916293410082899041469452608365883345202118080570476742980481668040709767137671023663 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH2)) = q11EdgeS004G009082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P01AtanDown ^ 2) 1 4 q11EdgeS004G009082P01AtanH2 q11EdgeS004G009082P01AtanH1 q11EdgeS004G009082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_21b0cb2be8e9d9d6 : q11EdgeS004G009082P01AtanH0 = N3.frac (138205980963085878819593183800051099502527716258106415838119096117989186917940375903258351736992494477281734844455238179) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P01AtanH0_exact : hsum (-q11EdgeS004G009082P01AtanDown ^ 2) 0 6 = q11EdgeS004G009082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56724582789 : Int) * (56724582789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3217678292586115018521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P01AtanDown ^ 2) = (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) := pow_two q11EdgeS004G009082P01AtanDown
  have hBridge8 : (q11EdgeS004G009082P01AtanDown ^ 2) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P01AtanDown ^ 2)) = N3.frac (-3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P01AtanH0 = N3.frac (138205980963085878819593183800051099502527716258106415838119096117989186917940375903258351736992494477281734844455238179) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_21b0cb2be8e9d9d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P01AtanH1 = N3.frac (455994170718916293410082899041469452608365883345202118080570476742980481668040709767137671023663) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07e1715e9a05f6d2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-3217678292586115018521 : Int) * (455994170718916293410082899041469452608365883345202118080570476742980481668040709767137671023663 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-489080848222688007629037352454421091352965973931956433058896664955753717729805448919865480202408578357595681424754141 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH1) = N3.frac (-489080848222688007629037352454421091352965973931956433058896664955753717729805448919865480202408578357595681424754141) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-489080848222688007629037352454421091352965973931956433058896664955753717729805448919865480202408578357595681424754141 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138205980963085878819593183800051099502527716258106415838119096117989186917940375903258351736992494477281734844455238179 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH1)) = N3.frac (138205980963085878819593183800051099502527716258106415838119096117989186917940375903258351736992494477281734844455238179) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138205980963085878819593183800051099502527716258106415838119096117989186917940375903258351736992494477281734844455238179 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138205980963085878819593183800051099502527716258106415838119096117989186917940375903258351736992494477281734844455238179 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P01AtanDown ^ 2)) * q11EdgeS004G009082P01AtanH1)) = q11EdgeS004G009082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P01AtanDown ^ 2) 0 5 q11EdgeS004G009082P01AtanH1 q11EdgeS004G009082P01AtanH0 q11EdgeS004G009082P01AtanH1_exact hBridge33
theorem q11EdgeS004G009082P01AtanP0_exact : (q11EdgeS004G009082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G009082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac7fd904f64252ec : q11EdgeS004G009082P01AtanP1 = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P01AtanP1_exact : (q11EdgeS004G009082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G009082P01AtanP1 = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ac7fd904f64252ec
  have hBridge2 : q11EdgeS004G009082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56724582789 : Int) * (56724582789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3217678292586115018521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P01AtanDown ^ 2) = (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) := pow_two q11EdgeS004G009082P01AtanDown
  have hBridge10 : (q11EdgeS004G009082P01AtanDown ^ 2) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3217678292586115018521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3217678292586115018521 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P01AtanP0 * (q11EdgeS004G009082P01AtanDown ^ 2)) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3217678292586115018521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3217678292586115018521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P01AtanP0 * (q11EdgeS004G009082P01AtanDown ^ 2)) = q11EdgeS004G009082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P01AtanDown ^ 2) 0 q11EdgeS004G009082P01AtanP0 q11EdgeS004G009082P01AtanP1 q11EdgeS004G009082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_84b6599b8e5dccdd : q11EdgeS004G009082P01AtanP2 = N3.frac (10353453594579896407763930107199872173027441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P01AtanP2_exact : (q11EdgeS004G009082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G009082P01AtanP2 = N3.frac (10353453594579896407763930107199872173027441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_84b6599b8e5dccdd
  have hBridge2 : q11EdgeS004G009082P01AtanP1 = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ac7fd904f64252ec
  have hBridge3 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56724582789 : Int) * (56724582789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3217678292586115018521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P01AtanDown ^ 2) = (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) := pow_two q11EdgeS004G009082P01AtanDown
  have hBridge10 : (q11EdgeS004G009082P01AtanDown ^ 2) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3217678292586115018521 : Int) * (3217678292586115018521 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10353453594579896407763930107199872173027441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P01AtanP1 * (q11EdgeS004G009082P01AtanDown ^ 2)) = N3.frac (10353453594579896407763930107199872173027441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10353453594579896407763930107199872173027441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10353453594579896407763930107199872173027441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P01AtanP1 * (q11EdgeS004G009082P01AtanDown ^ 2)) = q11EdgeS004G009082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P01AtanDown ^ 2) 1 q11EdgeS004G009082P01AtanP1 q11EdgeS004G009082P01AtanP2 q11EdgeS004G009082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a25efc2c0d2d45b4 : q11EdgeS004G009082P01AtanP3 = N3.frac (33314082884577416176214288174793078859302467420153583098356234761) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P01AtanP3_exact : (q11EdgeS004G009082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G009082P01AtanP3 = N3.frac (33314082884577416176214288174793078859302467420153583098356234761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a25efc2c0d2d45b4
  have hBridge2 : q11EdgeS004G009082P01AtanP2 = N3.frac (10353453594579896407763930107199872173027441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_84b6599b8e5dccdd
  have hBridge3 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56724582789 : Int) * (56724582789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3217678292586115018521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P01AtanDown ^ 2) = (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) := pow_two q11EdgeS004G009082P01AtanDown
  have hBridge10 : (q11EdgeS004G009082P01AtanDown ^ 2) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10353453594579896407763930107199872173027441 : Int) * (3217678292586115018521 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (33314082884577416176214288174793078859302467420153583098356234761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P01AtanP2 * (q11EdgeS004G009082P01AtanDown ^ 2)) = N3.frac (33314082884577416176214288174793078859302467420153583098356234761) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33314082884577416176214288174793078859302467420153583098356234761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (33314082884577416176214288174793078859302467420153583098356234761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P01AtanP2 * (q11EdgeS004G009082P01AtanDown ^ 2)) = q11EdgeS004G009082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P01AtanDown ^ 2) 2 q11EdgeS004G009082P01AtanP2 q11EdgeS004G009082P01AtanP3 q11EdgeS004G009082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_668b71c17d8ff270 : q11EdgeS004G009082P01AtanP4 = N3.frac (107194001335119377930558583187644153950655348380828106886703273919683085313599339008481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P01AtanP4_exact : (q11EdgeS004G009082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G009082P01AtanP4 = N3.frac (107194001335119377930558583187644153950655348380828106886703273919683085313599339008481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_668b71c17d8ff270
  have hBridge2 : q11EdgeS004G009082P01AtanP3 = N3.frac (33314082884577416176214288174793078859302467420153583098356234761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a25efc2c0d2d45b4
  have hBridge3 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56724582789 : Int) * (56724582789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3217678292586115018521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P01AtanDown ^ 2) = (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) := pow_two q11EdgeS004G009082P01AtanDown
  have hBridge10 : (q11EdgeS004G009082P01AtanDown ^ 2) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33314082884577416176214288174793078859302467420153583098356234761 : Int) * (3217678292586115018521 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (107194001335119377930558583187644153950655348380828106886703273919683085313599339008481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P01AtanP3 * (q11EdgeS004G009082P01AtanDown ^ 2)) = N3.frac (107194001335119377930558583187644153950655348380828106886703273919683085313599339008481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107194001335119377930558583187644153950655348380828106886703273919683085313599339008481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (107194001335119377930558583187644153950655348380828106886703273919683085313599339008481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P01AtanP3 * (q11EdgeS004G009082P01AtanDown ^ 2)) = q11EdgeS004G009082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P01AtanDown ^ 2) 3 q11EdgeS004G009082P01AtanP3 q11EdgeS004G009082P01AtanP4 q11EdgeS004G009082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0bce459b2d07990e : q11EdgeS004G009082P01AtanP5 = N3.frac (344915811191460653673575829480674099424631326169833683349117601165911472175218993328168817270581199091076601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P01AtanP5_exact : (q11EdgeS004G009082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G009082P01AtanP5 = N3.frac (344915811191460653673575829480674099424631326169833683349117601165911472175218993328168817270581199091076601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0bce459b2d07990e
  have hBridge2 : q11EdgeS004G009082P01AtanP4 = N3.frac (107194001335119377930558583187644153950655348380828106886703273919683085313599339008481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_668b71c17d8ff270
  have hBridge3 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56724582789 : Int) * (56724582789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3217678292586115018521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P01AtanDown ^ 2) = (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) := pow_two q11EdgeS004G009082P01AtanDown
  have hBridge10 : (q11EdgeS004G009082P01AtanDown ^ 2) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107194001335119377930558583187644153950655348380828106886703273919683085313599339008481 : Int) * (3217678292586115018521 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (344915811191460653673575829480674099424631326169833683349117601165911472175218993328168817270581199091076601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P01AtanP4 * (q11EdgeS004G009082P01AtanDown ^ 2)) = N3.frac (344915811191460653673575829480674099424631326169833683349117601165911472175218993328168817270581199091076601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (344915811191460653673575829480674099424631326169833683349117601165911472175218993328168817270581199091076601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (344915811191460653673575829480674099424631326169833683349117601165911472175218993328168817270581199091076601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P01AtanP4 * (q11EdgeS004G009082P01AtanDown ^ 2)) = q11EdgeS004G009082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P01AtanDown ^ 2) 4 q11EdgeS004G009082P01AtanP4 q11EdgeS004G009082P01AtanP5 q11EdgeS004G009082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dd433eef5e99a086 : q11EdgeS004G009082P01AtanP6 = N3.frac (1109828118440493938162263700640789347229649145915678133344486423934324946528329468885966491874634456304248674120546242360944727121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P01AtanP6_exact : (q11EdgeS004G009082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G009082P01AtanP6 = N3.frac (1109828118440493938162263700640789347229649145915678133344486423934324946528329468885966491874634456304248674120546242360944727121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dd433eef5e99a086
  have hBridge2 : q11EdgeS004G009082P01AtanP5 = N3.frac (344915811191460653673575829480674099424631326169833683349117601165911472175218993328168817270581199091076601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0bce459b2d07990e
  have hBridge3 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56724582789 : Int) * (56724582789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3217678292586115018521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P01AtanDown ^ 2) = (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanDown) := pow_two q11EdgeS004G009082P01AtanDown
  have hBridge10 : (q11EdgeS004G009082P01AtanDown ^ 2) = N3.frac (3217678292586115018521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (344915811191460653673575829480674099424631326169833683349117601165911472175218993328168817270581199091076601 : Int) * (3217678292586115018521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1109828118440493938162263700640789347229649145915678133344486423934324946528329468885966491874634456304248674120546242360944727121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P01AtanP5 * (q11EdgeS004G009082P01AtanDown ^ 2)) = N3.frac (1109828118440493938162263700640789347229649145915678133344486423934324946528329468885966491874634456304248674120546242360944727121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1109828118440493938162263700640789347229649145915678133344486423934324946528329468885966491874634456304248674120546242360944727121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1109828118440493938162263700640789347229649145915678133344486423934324946528329468885966491874634456304248674120546242360944727121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P01AtanP5 * (q11EdgeS004G009082P01AtanDown ^ 2)) = q11EdgeS004G009082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P01AtanDown ^ 2) 5 q11EdgeS004G009082P01AtanP5 q11EdgeS004G009082P01AtanP6 q11EdgeS004G009082P01AtanP5_exact hBridge19
def q11EdgeS004G009082P01AtanSeries : QI := ⟨((30802159277952393232072903960969728706537571610488631567366798374256573417552425702457176446044282749325962562411604286882649902094009040704193742144307837 : Rat) / (715 * 2 ^ 507)), ((30802159278231785298216067158510027458277702963667777066475922564060287093216485703702049587438130762293092683860851504703738135429924877474858973084482947 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS004G009082P01AtanShifted : QI := ⟨((9936622689139654888952469291257151656430676333734157674874753849510463254396346886245648486476446000673220563779470152846613572495332335545349331498960351797624901695469 : Rat) / (68187713623046875 * 2 ^ 507)), ((9936622689166299792778450871458263312584102084017062228090816237922122137942325590055500082496930890990466417122344747987641645996788065236682373412787673073763326920723 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS004G009082P01AtanPositive : QI := ⟨((34941409650670662574635690350069123950501511472243646163153801675552535976409852401265118460758369191720263419958068768897258092539709205439904486354803907065367609440237 : Rat) / (68187713623046875 * 2 ^ 507)), ((34941409650697307478604523143932695411162959111761886006520919914972543939819146127547427067547246556814214480577128756638559846409280502194933227635715460277121873119251 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS004G009082P01AtanValue : QI := ⟨((21010981689 : Rat) / 17179869184), ((672351414049 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ef70e3f0c5b569ec : q11EdgeS004G009082P01AtanSeries.lo = N3.frac (30802159277952393232072903960969728706537571610488631567366798374256573417552425702457176446044282749325962562411604286882649902094009040704193742144307837) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d46fc391953bc04 : q11EdgeS004G009082P01AtanSeries.hi = N3.frac (30802159278231785298216067158510027458277702963667777066475922564060287093216485703702049587438130762293092683860851504703738135429924877474858973084482947) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P01AtanSeries_exact : atser q11EdgeS004G009082P01AtanRatio = q11EdgeS004G009082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082P01AtanRatio q11EdgeS004G009082P01AtanDown q11EdgeS004G009082P01AtanUp q11EdgeS004G009082P01AtanH0 q11EdgeS004G009082P01AtanP6 q11EdgeS004G009082P01AtanSeries
    q11EdgeS004G009082P01AtanDown_exact q11EdgeS004G009082P01AtanUp_exact q11EdgeS004G009082P01AtanH0_exact q11EdgeS004G009082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P01AtanDown = N3.frac (56724582789) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G009082P01AtanUp = N3.frac (113449165579) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G009082P01AtanH0 = N3.frac (138205980963085878819593183800051099502527716258106415838119096117989186917940375903258351736992494477281734844455238179) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_21b0cb2be8e9d9d6
  have hBridge7 : q11EdgeS004G009082P01AtanP6 = N3.frac (1109828118440493938162263700640789347229649145915678133344486423934324946528329468885966491874634456304248674120546242360944727121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dd433eef5e99a086
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (56724582789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56724582789 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G009082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (56724582789 : Int) * (138205980963085878819593183800051099502527716258106415838119096117989186917940375903258351736992494477281734844455238179 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (7839676609075522886018835149766092216161610155650058677581447489786726145533504602290159027960712706848193047861847195689399101231 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanH0) = N3.frac (7839676609075522886018835149766092216161610155650058677581447489786726145533504602290159027960712706848193047861847195689399101231) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56724582789 : Int) * (1109828118440493938162263700640789347229649145915678133344486423934324946528329468885966491874634456304248674120546242360944727121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (62954536986037895965337973802647967677237500772917025487976301611149166528174223091690405868622598025742356887594407090706267993828178120469 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanP6) = N3.frac (62954536986037895965337973802647967677237500772917025487976301611149166528174223091690405868622598025742356887594407090706267993828178120469) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (62954536986037895965337973802647967677237500772917025487976301611149166528174223091690405868622598025742356887594407090706267993828178120469 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (62954536986037895965337973802647967677237500772917025487976301611149166528174223091690405868622598025742356887594407090706267993828178120469 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanP6) / (13 : Rat)) = N3.frac (62954536986037895965337973802647967677237500772917025487976301611149166528174223091690405868622598025742356887594407090706267993828178120469) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((7839676609075522886018835149766092216161610155650058677581447489786726145533504602290159027960712706848193047861847195689399101231 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (62954536986037895965337973802647967677237500772917025487976301611149166528174223091690405868622598025742356887594407090706267993828178120469 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (30802159277952393232072903960969728706537571610488631567366798374256573417552425702457176446044282749325962562411604286882649902094009040704193742144307837 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanH0) - ((q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanP6) / (13 : Rat))) = N3.frac (30802159277952393232072903960969728706537571610488631567366798374256573417552425702457176446044282749325962562411604286882649902094009040704193742144307837) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((7839676609075522886018835149766092216161610155650058677581447489786726145533504602290159027960712706848193047861847195689399101231 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (62954536986037895965337973802647967677237500772917025487976301611149166528174223091690405868622598025742356887594407090706267993828178120469 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (30802159277959318231141368129525915883655862886933127692451819247060250810729652110775275610584368693971511048194435946140285286873986730183514841737559427 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanH0) + ((q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanP6) / (13 : Rat))) = N3.frac (30802159277959318231141368129525915883655862886933127692451819247060250810729652110775275610584368693971511048194435946140285286873986730183514841737559427) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((113449165579 : Int) * 549755813888 - (56724582789 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G009082P01AtanUp - q11EdgeS004G009082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((30802159277959318231141368129525915883655862886933127692451819247060250810729652110775275610584368693971511048194435946140285286873986730183514841737559427 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (30802159278231785298216067158510027458277702963667777066475922564060287093216485703702049587438130762293092683860851504703738135429924877474858973084482947 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanH0) + ((q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P01AtanUp - q11EdgeS004G009082P01AtanDown)) = N3.frac (30802159278231785298216067158510027458277702963667777066475922564060287093216485703702049587438130762293092683860851504703738135429924877474858973084482947) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G009082P01AtanSeries.lo = N3.frac (30802159277952393232072903960969728706537571610488631567366798374256573417552425702457176446044282749325962562411604286882649902094009040704193742144307837) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef70e3f0c5b569ec
  have hBridge52 : q11EdgeS004G009082P01AtanSeries.hi = N3.frac (30802159278231785298216067158510027458277702963667777066475922564060287093216485703702049587438130762293092683860851504703738135429924877474858973084482947) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d46fc391953bc04
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (30802159277952393232072903960969728706537571610488631567366798374256573417552425702457176446044282749325962562411604286882649902094009040704193742144307837 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (30802159277952393232072903960969728706537571610488631567366798374256573417552425702457176446044282749325962562411604286882649902094009040704193742144307837 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanH0) - ((q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanP6) / (13 : Rat))) = q11EdgeS004G009082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (30802159278231785298216067158510027458277702963667777066475922564060287093216485703702049587438130762293092683860851504703738135429924877474858973084482947 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (30802159278231785298216067158510027458277702963667777066475922564060287093216485703702049587438130762293092683860851504703738135429924877474858973084482947 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanH0) + ((q11EdgeS004G009082P01AtanDown * q11EdgeS004G009082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P01AtanUp - q11EdgeS004G009082P01AtanDown)) = q11EdgeS004G009082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_63cb9256238bb9ee : q11EdgeS004G009082P01AtanShifted.lo = N3.frac (9936622689139654888952469291257151656430676333734157674874753849510463254396346886245648486476446000673220563779470152846613572495332335545349331498960351797624901695469) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6047e50309ef4404 : q11EdgeS004G009082P01AtanShifted.hi = N3.frac (9936622689166299792778450871458263312584102084017062228090816237922122137942325590055500082496930890990466417122344747987641645996788065236682373412787673073763326920723) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P01AtanShifted_exact : atanS q11EdgeS004G009082P01AtanReduced = q11EdgeS004G009082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082P01AtanReduced q11EdgeS004G009082P01AtanRatio q11EdgeS004G009082P01AtanIndex q11EdgeS004G009082P01AtanSeries q11EdgeS004G009082P01AtanShifted
    q11EdgeS004G009082P01AtanIndex_exact q11EdgeS004G009082P01AtanRatio_exact q11EdgeS004G009082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G009082P01AtanSeries.lo = N3.frac (30802159277952393232072903960969728706537571610488631567366798374256573417552425702457176446044282749325962562411604286882649902094009040704193742144307837) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef70e3f0c5b569ec
  have hBridge9 : q11EdgeS004G009082P01AtanSeries.hi = N3.frac (30802159278231785298216067158510027458277702963667777066475922564060287093216485703702049587438130762293092683860851504703738135429924877474858973084482947) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d46fc391953bc04
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (30802159277952393232072903960969728706537571610488631567366798374256573417552425702457176446044282749325962562411604286882649902094009040704193742144307837 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (9936622689139654888952469291257151656430676333734157674874753849510463254396346886245648486476446000673220563779470152846613572495332335545349331498960351797624901695469 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G009082P01AtanSeries.lo) = N3.frac (9936622689139654888952469291257151656430676333734157674874753849510463254396346886245648486476446000673220563779470152846613572495332335545349331498960351797624901695469) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (30802159278231785298216067158510027458277702963667777066475922564060287093216485703702049587438130762293092683860851504703738135429924877474858973084482947 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (9936622689166299792778450871458263312584102084017062228090816237922122137942325590055500082496930890990466417122344747987641645996788065236682373412787673073763326920723 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G009082P01AtanSeries.hi) = N3.frac (9936622689166299792778450871458263312584102084017062228090816237922122137942325590055500082496930890990466417122344747987641645996788065236682373412787673073763326920723) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G009082P01AtanShifted.lo = N3.frac (9936622689139654888952469291257151656430676333734157674874753849510463254396346886245648486476446000673220563779470152846613572495332335545349331498960351797624901695469) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63cb9256238bb9ee
  have hBridge21 : q11EdgeS004G009082P01AtanShifted.hi = N3.frac (9936622689166299792778450871458263312584102084017062228090816237922122137942325590055500082496930890990466417122344747987641645996788065236682373412787673073763326920723) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6047e50309ef4404
  have hInt22 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (9936622689139654888952469291257151656430676333734157674874753849510463254396346886245648486476446000673220563779470152846613572495332335545349331498960351797624901695469 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (9936622689139654888952469291257151656430676333734157674874753849510463254396346886245648486476446000673220563779470152846613572495332335545349331498960351797624901695469 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G009082P01AtanSeries.lo) = q11EdgeS004G009082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (9936622689166299792778450871458263312584102084017062228090816237922122137942325590055500082496930890990466417122344747987641645996788065236682373412787673073763326920723 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (9936622689166299792778450871458263312584102084017062228090816237922122137942325590055500082496930890990466417122344747987641645996788065236682373412787673073763326920723 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G009082P01AtanSeries.hi) = q11EdgeS004G009082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G009082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1661d63067e95162 : q11EdgeS004G009082P01AtanPositive.lo = N3.frac (34941409650670662574635690350069123950501511472243646163153801675552535976409852401265118460758369191720263419958068768897258092539709205439904486354803907065367609440237) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40c957fc163fcbf6 : q11EdgeS004G009082P01AtanPositive.hi = N3.frac (34941409650697307478604523143932695411162959111761886006520919914972543939819146127547427067547246556814214480577128756638559846409280502194933227635715460277121873119251) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P01AtanPositive_exact : atanP q11EdgeS004G009082P01AtanMagnitude = q11EdgeS004G009082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082P01AtanMagnitude q11EdgeS004G009082P01AtanReduced q11EdgeS004G009082P01AtanShifted q11EdgeS004G009082P01AtanPositive
    q11EdgeS004G009082P01AtanReduced_exact q11EdgeS004G009082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P01AtanMagnitude = N3.frac (77336193412407591647) (28036928715625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28036928715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28036928715624999999 rfl
  have hInt7 : (1 : Int) * 28036928715625000000 < (77336193412407591647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49299264696782591646 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082P01AtanShifted.lo = N3.frac (9936622689139654888952469291257151656430676333734157674874753849510463254396346886245648486476446000673220563779470152846613572495332335545349331498960351797624901695469) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63cb9256238bb9ee
  have hBridge24 : q11EdgeS004G009082P01AtanShifted.hi = N3.frac (9936622689166299792778450871458263312584102084017062228090816237922122137942325590055500082496930890990466417122344747987641645996788065236682373412787673073763326920723) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6047e50309ef4404
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) - (9936622689166299792778450871458263312584102084017062228090816237922122137942325590055500082496930890990466417122344747987641645996788065236682373412787673073763326920723 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (34941409650670662574635690350069123950501511472243646163153801675552535976409852401265118460758369191720263419958068768897258092539709205439904486354803907065367609440237 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P01AtanShifted.hi) = N3.frac (34941409650670662574635690350069123950501511472243646163153801675552535976409852401265118460758369191720263419958068768897258092539709205439904486354803907065367609440237) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) - (9936622689139654888952469291257151656430676333734157674874753849510463254396346886245648486476446000673220563779470152846613572495332335545349331498960351797624901695469 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (34941409650697307478604523143932695411162959111761886006520919914972543939819146127547427067547246556814214480577128756638559846409280502194933227635715460277121873119251 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P01AtanShifted.lo) = N3.frac (34941409650697307478604523143932695411162959111761886006520919914972543939819146127547427067547246556814214480577128756638559846409280502194933227635715460277121873119251) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082P01AtanPositive.lo = N3.frac (34941409650670662574635690350069123950501511472243646163153801675552535976409852401265118460758369191720263419958068768897258092539709205439904486354803907065367609440237) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1661d63067e95162
  have hBridge46 : q11EdgeS004G009082P01AtanPositive.hi = N3.frac (34941409650697307478604523143932695411162959111761886006520919914972543939819146127547427067547246556814214480577128756638559846409280502194933227635715460277121873119251) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40c957fc163fcbf6
  have hInt47 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (34941409650670662574635690350069123950501511472243646163153801675552535976409852401265118460758369191720263419958068768897258092539709205439904486354803907065367609440237 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (34941409650670662574635690350069123950501511472243646163153801675552535976409852401265118460758369191720263419958068768897258092539709205439904486354803907065367609440237 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P01AtanShifted.hi) = q11EdgeS004G009082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (34941409650697307478604523143932695411162959111761886006520919914972543939819146127547427067547246556814214480577128756638559846409280502194933227635715460277121873119251 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (34941409650697307478604523143932695411162959111761886006520919914972543939819146127547427067547246556814214480577128756638559846409280502194933227635715460277121873119251 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P01AtanShifted.lo) = q11EdgeS004G009082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082P01AtanValue_exact : atanI q11EdgeS004G009082P01AtanArgument = q11EdgeS004G009082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082P01AtanArgument q11EdgeS004G009082P01AtanMagnitude q11EdgeS004G009082P01AtanPositive q11EdgeS004G009082P01AtanValue
    q11EdgeS004G009082P01AtanMagnitude_exact q11EdgeS004G009082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P01AtanArgument = N3.frac (77336193412407591647) (28036928715625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28036928715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28036928715624999999 rfl
  have hInt7 : (0 : Int) * 28036928715625000000 ≤ (77336193412407591647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77336193412407591647 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P01AtanPositive.lo = N3.frac (34941409650670662574635690350069123950501511472243646163153801675552535976409852401265118460758369191720263419958068768897258092539709205439904486354803907065367609440237) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1661d63067e95162
  have hBridge10 : q11EdgeS004G009082P01AtanPositive.hi = N3.frac (34941409650697307478604523143932695411162959111761886006520919914972543939819146127547427067547246556814214480577128756638559846409280502194933227635715460277121873119251) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40c957fc163fcbf6
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1344702828096 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) ≤ (34941409650670662574635690350069123950501511472243646163153801675552535976409852401265118460758369191720263419958068768897258092539709205439904486354803907065367609440237 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25805123554066112304353036750716952119945435682798186034497726419260974254945055482627213325098403601733402412701104137371722936797344701667679566534967491460808061222912 rfl
  have hInt13 : (34941409650670662574635690350069123950501511472243646163153801675552535976409852401265118460758369191720263419958068768897258092539709205439904486354803907065367609440237 : Int) * 1099511627776 < ((1344702828096 : Int)+1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2765119178425848597251341096350105910265734518871629938165278075230427898733439472713828130138674918321333660922009275367416936619501685455488124217032508539191938777087 rfl
  have hBridge14 : (rdn q11EdgeS004G009082P01AtanPositive.lo) = N3.frac (1344702828096) 1099511627776 := root129_rdn_cert (1344702828096 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1344702828098 : Int)-1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) < (34941409650697307478604523143932695411162959111761886006520919914972543939819146127547427067547246556814214480577128756638559846409280502194933227635715460277121873119251 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26531262556280699354453979684416137865027020104087822240786967915804763612432289688899447935953298914222963711507287706968626353789296353983941024723338765681805571915775 rfl
  have hInt17 : (34941409650697307478604523143932695411162959111761886006520919914972543939819146127547427067547246556814214480577128756638559846409280502194933227635715460277121873119251 : Int) * 1099511627776 ≤ (1344702828098 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2038980176211261547150398162650920165184150097581993731876036578686638541246205266441593519283779605831772362115825705770513519627550033139226666028661234318194428084224 rfl
  have hBridge18 : (rup q11EdgeS004G009082P01AtanPositive.hi) = N3.frac (1344702828098) 1099511627776 := root129_rup_cert (1344702828098 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082P01AtanValue.lo = N3.frac (21010981689) (17179869184) := rfl
  have hBridge20 : q11EdgeS004G009082P01AtanValue.hi = N3.frac (672351414049) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1344702828096 : Int) * 17179869184 = (21010981689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082P01AtanPositive.lo) = q11EdgeS004G009082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1344702828098 : Int) * 549755813888 = (672351414049 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082P01AtanPositive.hi) = q11EdgeS004G009082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082P01 : EV := ⟨⟨((93568621931 : Rat) / 549755813888), ((93568621933 : Rat) / 549755813888)⟩, ⟨((1431641803841 : Rat) / 2199023255552), ((1431641803843 : Rat) / 2199023255552)⟩, ⟨((21010981689 : Rat) / 17179869184), ((672351414049 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G009082P01AtU_exact : edge q11EdgeS004G009082P01U q11EdgeS004G009082Y = q11EdgeS004G009082P01 := by
  refine q11Edge082_exact q11EdgeS004G009082P01U q11EdgeS004G009082Y q11EdgeS004G009082P01LogArgument q11EdgeS004G009082P01AtanArgument q11EdgeS004G009082P01LogValue q11EdgeS004G009082P01AtanValue q11EdgeS004G009082P01
    q11EdgeS004G009082P01LogArgument_exact q11EdgeS004G009082P01AtanArgument_exact q11EdgeS004G009082P01LogValue_exact q11EdgeS004G009082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P01U = N3.frac (77336193412407591647) (42899836419635202500) := rfl
  have hBridge5 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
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
  have hInt17 : 0 < (42899836419635202500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42899836419635202499 rfl
  have hInt18 : (0 : Int) * 42899836419635202500 ≤ (77336193412407591647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77336193412407591647 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082P01LogValue.lo = N3.frac (1431641803841) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G009082P01LogValue.hi = N3.frac (1431641803843) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1431641803841 : Int) * (2199023255552 : Int) = (1431641803841 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P01LogValue.lo) = N3.frac (1431641803841) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1431641803843 : Int) * (2199023255552 : Int) = (1431641803843 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P01LogValue.hi) = N3.frac (1431641803843) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082P01AtanValue.lo = N3.frac (21010981689) (17179869184) := rfl
  have hBridge37 : q11EdgeS004G009082P01AtanValue.hi = N3.frac (672351414049) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1431641803841 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-767381451711 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P01LogValue.lo) - (1 : Rat)) = N3.frac (-767381451711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (94337737946154458617772769280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77336193412407591647 : Int) * (-767381451711 : Int) * (94337737946154458617772769280000 : Int) = (-59346360370616012597712137458017 : Int) * 42899836419635202500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P01LogValue.lo) - (1 : Rat))) = N3.frac (-59346360370616012597712137458017) (94337737946154458617772769280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (18425339442608292698783744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (21010981689 : Int) * (18425339442608292698783744 : Int) = (14727084896494879079765625 : Int) * 17159934567854081 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082P01AtanValue.lo) = N3.frac (14727084896494879079765625) (18425339442608292698783744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (94337737946154458617772769280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (18425339442608292698783744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (94337737946154458617772769280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-59346360370616012597712137458017 : Int) * 18425339442608292698783744 + (14727084896494879079765625 : Int) * 94337737946154458617772769280000) * (94337737946154458617772769280000 : Int) = (16056314299437768290687862541983 : Int) * 94337737946154458617772769280000 * 18425339442608292698783744 := rfl
  have hBridge57 : ((q11EdgeS004G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P01AtanValue.lo)) = N3.frac (16056314299437768290687862541983) (94337737946154458617772769280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1431641803843 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-767381451709 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P01LogValue.hi) - (1 : Rat)) = N3.frac (-767381451709) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (94337737946154458617772769280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (77336193412407591647 : Int) * (-767381451709 : Int) * (94337737946154458617772769280000 : Int) = (-59346360370461340210887322274723 : Int) * 42899836419635202500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P01LogValue.hi) - (1 : Rat))) = N3.frac (-59346360370461340210887322274723) (94337737946154458617772769280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (589610862163465366361079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (672351414049 : Int) * (589610862163465366361079808 : Int) = (471266716688537053770390625 : Int) * 17159934567854081 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082P01AtanValue.hi) = N3.frac (471266716688537053770390625) (589610862163465366361079808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (94337737946154458617772769280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (589610862163465366361079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (94337737946154458617772769280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-59346360370461340210887322274723 : Int) * 589610862163465366361079808 + (471266716688537053770390625 : Int) * 94337737946154458617772769280000) * (94337737946154458617772769280000 : Int) = (16056314299704588392375177725277 : Int) * 94337737946154458617772769280000 * 589610862163465366361079808 := rfl
  have hBridge77 : ((q11EdgeS004G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P01AtanValue.hi)) = N3.frac (16056314299704588392375177725277) (94337737946154458617772769280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (94337737946154458617772769280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (187137243862 : Int) * 94337737946154458617772769280000 ≤ (16056314299437768290687862541983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38927747434198714207443309559808 rfl
  have hInt80 : (16056314299437768290687862541983 : Int) * 1099511627776 < ((187137243862 : Int)+1) * 94337737946154458617772769280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55409990511955744410329459720191 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P01AtanValue.lo))) = N3.frac (187137243862) 1099511627776 := root129_rdn_cert (187137243862 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (94337737946154458617772769280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((187137243866 : Int)-1) * 94337737946154458617772769280000 < (16056314299704588392375177725277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49286337925313099708870743293951 rfl
  have hInt84 : (16056314299704588392375177725277 : Int) * 1099511627776 ≤ (187137243866 : Int) * 94337737946154458617772769280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45051400020841358908902025986048 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P01AtanValue.hi))) = N3.frac (187137243866) 1099511627776 := root129_rup_cert (187137243866 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082P01.g.lo = N3.frac (93568621931) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (187137243862 : Int) * 549755813888 = (93568621931 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P01AtanValue.lo))) = q11EdgeS004G009082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082P01.g.hi = N3.frac (93568621933) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (187137243866 : Int) * 549755813888 = (93568621933 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P01AtanValue.hi))) = q11EdgeS004G009082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082P01.l.lo = N3.frac (1431641803841) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1431641803841 : Int) * 2199023255552 = (1431641803841 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P01LogValue.lo) = q11EdgeS004G009082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082P01.l.hi = N3.frac (1431641803843) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1431641803843 : Int) * 2199023255552 = (1431641803843 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P01LogValue.hi) = q11EdgeS004G009082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082P01.a.lo = N3.frac (21010981689) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (21010981689 : Int) * 17179869184 = (21010981689 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS004G009082P01AtanValue.lo = q11EdgeS004G009082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082P01.a.hi = N3.frac (672351414049) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (672351414049 : Int) * 549755813888 = (672351414049 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G009082P01AtanValue.hi = q11EdgeS004G009082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082P01_exact : edge (q11EdgeS004G009082X - pinnedEdge 1) q11EdgeS004G009082Y = q11EdgeS004G009082P01 := by
  rw [q11EdgeS004G009082P01U_exact]
  exact q11EdgeS004G009082P01AtU_exact

end Li2Lean.P0.Q11Data
end
