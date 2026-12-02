/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G027.Coordinates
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
def q11EdgeS002G027082P00U : Rat := ((10768334822014164763239 : Rat) / 5034145872028573805000)
def q11EdgeS002G027082P00LogArgument : Rat := ((116852356676528052964466519057433616925771121 : Rat) / 25342624660862329788976982382332178025000000)
def q11EdgeS002G027082P00AtanArgument : Rat := ((1196481646890462751471 : Rat) / 105134941950000000000)
theorem q11EdgeS002G027082P00U_exact : q11EdgeS002G027082X - pinnedEdge 0 = q11EdgeS002G027082P00U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 32 - (8 : Int) * 5034145872028573805000) * (5034145872028573805000 : Int) = (10768334822014164763239 : Int) * 5034145872028573805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G027082X - pinnedEdge 0) = N3.frac (10768334822014164763239) (5034145872028573805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082P00U = N3.frac (10768334822014164763239) (5034145872028573805000) := rfl
  have hInt9 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10768334822014164763239 : Int) * 5034145872028573805000 = (10768334822014164763239 : Int) * 5034145872028573805000 := rfl
  have hBridge12 : (q11EdgeS002G027082X - pinnedEdge 0) = q11EdgeS002G027082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082P00LogArgument_exact : q11EdgeS002G027082P00U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082P00LogArgument := by
  have hBridge1 : q11EdgeS002G027082P00U = N3.frac (10768334822014164763239) (5034145872028573805000) := rfl
  have hInt2 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10768334822014164763239 : Int) * (10768334822014164763239 : Int) * (25342624660862329788976982382332178025000000 : Int) = (115957034839002833510464019057433616925771121 : Int) * 5034145872028573805000 * 5034145872028573805000 := rfl
  have hBridge6 : (q11EdgeS002G027082P00U * q11EdgeS002G027082P00U) = N3.frac (115957034839002833510464019057433616925771121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00U ^ 2) = (q11EdgeS002G027082P00U * q11EdgeS002G027082P00U) := pow_two q11EdgeS002G027082P00U
  have hBridge8 : (q11EdgeS002G027082P00U ^ 2) = N3.frac (115957034839002833510464019057433616925771121) (25342624660862329788976982382332178025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt10 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189242895510000000 : Int) * (189242895510000000 : Int) * (1013704986434493191559079295293287121 : Int) = (35812873501008778160100000000000000 : Int) * 1006829174405714761 * 1006829174405714761 := rfl
  have hBridge14 : (q11EdgeS002G027082Y * q11EdgeS002G027082Y) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G027082Y ^ 2) = (q11EdgeS002G027082Y * q11EdgeS002G027082Y) := pow_two q11EdgeS002G027082Y
  have hBridge16 : (q11EdgeS002G027082Y ^ 2) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := hBridge15.trans hBridge14
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((115957034839002833510464019057433616925771121 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 25342624660862329788976982382332178025000000) * (25342624660862329788976982382332178025000000 : Int) = (116852356676528052964466519057433616925771121 : Int) * 25342624660862329788976982382332178025000000 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082P00U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (116852356676528052964466519057433616925771121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082P00LogArgument = N3.frac (116852356676528052964466519057433616925771121) (25342624660862329788976982382332178025000000) := rfl
  have hInt23 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116852356676528052964466519057433616925771121 : Int) * 25342624660862329788976982382332178025000000 = (116852356676528052964466519057433616925771121 : Int) * 25342624660862329788976982382332178025000000 := rfl
  have hBridge26 : ((q11EdgeS002G027082P00U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082P00AtanArgument_exact : q11EdgeS002G027082P00U / q11EdgeS002G027082Y = q11EdgeS002G027082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G027082P00U = N3.frac (10768334822014164763239) (5034145872028573805000) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105134941950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10768334822014164763239 : Int) * 1006829174405714761 * (105134941950000000000 : Int) = (1196481646890462751471 : Int) * 5034145872028573805000 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082P00U / q11EdgeS002G027082Y) = N3.frac (1196481646890462751471) (105134941950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082P00AtanArgument = N3.frac (1196481646890462751471) (105134941950000000000) := rfl
  have hInt10 : (105134941950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (105134941950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1196481646890462751471 : Int) * 105134941950000000000 = (1196481646890462751471 : Int) * 105134941950000000000 := rfl
  have hBridge13 : (q11EdgeS002G027082P00U / q11EdgeS002G027082Y) = q11EdgeS002G027082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082P00LogK : Int := 2
def q11EdgeS002G027082P00LogDown : Rat := ((1267435068567 : Rat) / 1099511627776)
def q11EdgeS002G027082P00LogUp : Rat := ((158429383571 : Rat) / 137438953472)
def q11EdgeS002G027082P00LogY : Rat := ((167923440791 : Rat) / 2366946696343)
theorem q11EdgeS002G027082P00LogK_exact : logRed q11EdgeS002G027082P00LogArgument = q11EdgeS002G027082P00LogK := by
  have hBridge1 : q11EdgeS002G027082P00LogArgument = N3.frac (116852356676528052964466519057433616925771121) (25342624660862329788976982382332178025000000) := rfl
  have hInt2 : (25342624660862329788976982382332178025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3179578068055940179381697062993704463484719 : Int) * 116852356676528052964466519057433616925771121 + (14660722615014901599673665356790289885625035 : Int) * 25342624660862329788976982382332178025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082P00LogArgument.num = (116852356676528052964466519057433616925771121 : Int) ∧ q11EdgeS002G027082P00LogArgument.den = (25342624660862329788976982382332178025000000 : Nat) := N3.canonical hInt2 (-3179578068055940179381697062993704463484719) (14660722615014901599673665356790289885625035) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116852356676528052964466519057433616925771121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116852356676528052964466519057433616925771121 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116852356676528052964466519057433616925771121 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25342624660862329788976982382332178025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25342624660862329788976982382332178025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25342624660862329788976982382332178025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101370498643449319155907929529328712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116852356676528052964466519057433616925771121 : Int) * 1 * (101370498643449319155907929529328712100000000 : Int) = (116852356676528052964466519057433616925771121 : Int) * 25342624660862329788976982382332178025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082P00LogArgument / pow2z (2 : Int)) = N3.frac (116852356676528052964466519057433616925771121) (101370498643449319155907929529328712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101370498643449319155907929529328712100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101370498643449319155907929529328712099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116852356676528052964466519057433616925771121 : Int) * 3 ≤ (4 : Int) * 101370498643449319155907929529328712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54924924544213117730232160945013997622686637 rfl
  have hBridge42 : (q11EdgeS002G027082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101370498643449319155907929529328712100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101370498643449319155907929529328712099999999 rfl
  have hInt45 : (2 : Int) * 101370498643449319155907929529328712100000000 ≤ (116852356676528052964466519057433616925771121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147816072742685520581583698113643426577313363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G027082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G027082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116852356676528052964466519057433616925771121 : Int) - (Nat.log2 25342624660862329788976982382332178025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G027082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G027082P00LogDown_exact : rdn (q11EdgeS002G027082P00LogArgument / pow2z q11EdgeS002G027082P00LogK) = q11EdgeS002G027082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G027082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P00LogArgument = N3.frac (116852356676528052964466519057433616925771121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101370498643449319155907929529328712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116852356676528052964466519057433616925771121 : Int) * 1 * (101370498643449319155907929529328712100000000 : Int) = (116852356676528052964466519057433616925771121 : Int) * 25342624660862329788976982382332178025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P00LogArgument / pow2z q11EdgeS002G027082P00LogK) = N3.frac (116852356676528052964466519057433616925771121) (101370498643449319155907929529328712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101370498643449319155907929529328712100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1267435068567 : Int) * 101370498643449319155907929529328712100000000 ≤ (116852356676528052964466519057433616925771121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39932697330891430147621121172527654022256896 rfl
  have hInt18 : (116852356676528052964466519057433616925771121 : Int) * 1099511627776 < ((1267435068567 : Int)+1) * 101370498643449319155907929529328712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61437801312557889008286808356801058077743103 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082P00LogArgument / pow2z q11EdgeS002G027082P00LogK)) = N3.frac (1267435068567) 1099511627776 := root129_rdn_cert (1267435068567 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P00LogDown = N3.frac (1267435068567) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267435068567 : Int) * 1099511627776 = (1267435068567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082P00LogArgument / pow2z q11EdgeS002G027082P00LogK)) = q11EdgeS002G027082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P00LogUp_exact : rup (q11EdgeS002G027082P00LogArgument / pow2z q11EdgeS002G027082P00LogK) = q11EdgeS002G027082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G027082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P00LogArgument = N3.frac (116852356676528052964466519057433616925771121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101370498643449319155907929529328712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116852356676528052964466519057433616925771121 : Int) * 1 * (101370498643449319155907929529328712100000000 : Int) = (116852356676528052964466519057433616925771121 : Int) * 25342624660862329788976982382332178025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P00LogArgument / pow2z q11EdgeS002G027082P00LogK) = N3.frac (116852356676528052964466519057433616925771121) (101370498643449319155907929529328712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101370498643449319155907929529328712100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1267435068568 : Int)-1) * 101370498643449319155907929529328712100000000 < (116852356676528052964466519057433616925771121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39932697330891430147621121172527654022256895 rfl
  have hInt18 : (116852356676528052964466519057433616925771121 : Int) * 1099511627776 ≤ (1267435068568 : Int) * 101370498643449319155907929529328712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61437801312557889008286808356801058077743104 rfl
  have hBridge19 : (rup (q11EdgeS002G027082P00LogArgument / pow2z q11EdgeS002G027082P00LogK)) = N3.frac (1267435068568) 1099511627776 := root129_rup_cert (1267435068568 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P00LogUp = N3.frac (158429383571) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267435068568 : Int) * 137438953472 = (158429383571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082P00LogArgument / pow2z q11EdgeS002G027082P00LogK)) = q11EdgeS002G027082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P00LogY_exact : logCoordinate q11EdgeS002G027082P00LogDown = q11EdgeS002G027082P00LogY := by
  have hBridge1 : q11EdgeS002G027082P00LogDown = N3.frac (1267435068567) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1267435068567 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (167923440791 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082P00LogDown - (1 : Rat)) = N3.frac (167923440791) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1267435068567 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2366946696343 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082P00LogDown + (1 : Rat)) = N3.frac (2366946696343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167923440791 : Int) * 1099511627776 * (2366946696343 : Int) = (167923440791 : Int) * 1099511627776 * (2366946696343 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082P00LogDown - (1 : Rat)) / (q11EdgeS002G027082P00LogDown + (1 : Rat))) = N3.frac (167923440791) (2366946696343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082P00LogDown = ((q11EdgeS002G027082P00LogDown - (1 : Rat)) / (q11EdgeS002G027082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082P00LogDown = N3.frac (167923440791) (2366946696343) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hInt23 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (167923440791 : Int) * 2366946696343 = (167923440791 : Int) * 2366946696343 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082P00LogDown = q11EdgeS002G027082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082P00LogH0 : Rat := ((19156591712887045057054015747633471754747047750746855706886064380717265255609356940688721306735907614944827303823179508780130092 : Rat) / 19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785)
def q11EdgeS002G027082P00LogH1 : Rat := ((1141311223825072931298797572339995741859237509976833219482414718492167528385352285017854672413742621347 : Rat) / 3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465)
def q11EdgeS002G027082P00LogH2 : Rat := ((122300652063460146367370179585189809890915760470362624870211056286947778734432 : Rat) / 609304106729854082855978827637904590620870453324883256736668169931373598825785)
def q11EdgeS002G027082P00LogH3 : Rat := ((3119556843943021360483052010443244435882028647189455 : Rat) / 21751396520663119334085890615110693346625931096414293)
def q11EdgeS002G027082P00LogH4 : Rat := ((61880587834323256689661268 : Rat) / 554641229669575143107791251)
def q11EdgeS002G027082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P00LogP1 : Rat := ((28198281967088482705681 : Rat) / 5602436663329041849573649)
def q11EdgeS002G027082P00LogP2 : Rat := ((795143105895427509656999650698258630469673761 : Rat) / 31387296566613447812533752691357421856603075175201)
def q11EdgeS002G027082P00LogP3 : Rat := ((22421669504225761346729912933910656383229372179718434169190651336241 : Rat) / 175845341047576935889171378827678092531275744105305413199615633457827878449)
def q11EdgeS002G027082P00LogP4 : Rat := ((632252558853027046463958799530793773758280218573192613853457806207751714026208301771885121 : Rat) / 985162385760544329195898053435774576022351627174571950993625105591279249665001432853055716845390401)
def q11EdgeS002G027082P00LogP5 : Rat := ((17828435928950862184748972055328353309996984210705036962658289789191544403569402950892746623775993548961986072401 : Rat) / 5519309869317582342264878758533150073127809255257493294072450359957374978466451306145928491981059090436222126584532807143249)
def q11EdgeS002G027082P00LogP6 : Rat := ((502731263356727498622363086095356767346331633026850417449109123220691277706842708621510397839483468134912381107956432769468478840010081 : Rat) / 30921583968138646032596523463388792418098847319335548513157069690928650273651739613696311532916009649971858594780848878741381606894752719112318645601)
theorem q11EdgeS002G027082P00LogH6_exact : hsum (q11EdgeS002G027082P00LogY ^ 2) 6 0 = q11EdgeS002G027082P00LogH6 := by
  have hBridge1 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hInt2 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167923440791 : Int) * (167923440791 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 2366946696343 * 2366946696343 := rfl
  have hBridge6 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00LogY ^ 2) = (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) := pow_two q11EdgeS002G027082P00LogY
  have hBridge8 : (q11EdgeS002G027082P00LogY ^ 2) = N3.frac (28198281967088482705681) (5602436663329041849573649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082P00LogH5_exact : hsum (q11EdgeS002G027082P00LogY ^ 2) 5 1 = q11EdgeS002G027082P00LogH5 := by
  have hBridge1 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hInt2 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167923440791 : Int) * (167923440791 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 2366946696343 * 2366946696343 := rfl
  have hBridge6 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00LogY ^ 2) = (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) := pow_two q11EdgeS002G027082P00LogY
  have hBridge8 : (q11EdgeS002G027082P00LogY ^ 2) = N3.frac (28198281967088482705681) (5602436663329041849573649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28198281967088482705681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5602436663329041849573649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH6)) = q11EdgeS002G027082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P00LogY ^ 2) 5 0 q11EdgeS002G027082P00LogH6 q11EdgeS002G027082P00LogH5 q11EdgeS002G027082P00LogH6_exact hBridge32
theorem q11EdgeS002G027082P00LogH4_exact : hsum (q11EdgeS002G027082P00LogY ^ 2) 4 2 = q11EdgeS002G027082P00LogH4 := by
  have hBridge1 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hInt2 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167923440791 : Int) * (167923440791 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 2366946696343 * 2366946696343 := rfl
  have hBridge6 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00LogY ^ 2) = (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) := pow_two q11EdgeS002G027082P00LogY
  have hBridge8 : (q11EdgeS002G027082P00LogY ^ 2) = N3.frac (28198281967088482705681) (5602436663329041849573649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P00LogH4 = N3.frac (61880587834323256689661268) (554641229669575143107791251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61626803296619460345310139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28198281967088482705681 : Int) * (1 : Int) * (61626803296619460345310139 : Int) = (28198281967088482705681 : Int) * 5602436663329041849573649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH5) = N3.frac (28198281967088482705681) (61626803296619460345310139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61626803296619460345310139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (554641229669575143107791251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61626803296619460345310139 + (28198281967088482705681 : Int) * 9) * (554641229669575143107791251 : Int) = (61880587834323256689661268 : Int) * 9 * 61626803296619460345310139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH5)) = N3.frac (61880587834323256689661268) (554641229669575143107791251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (554641229669575143107791251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (554641229669575143107791251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61880587834323256689661268 : Int) * 554641229669575143107791251 = (61880587834323256689661268 : Int) * 554641229669575143107791251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH5)) = q11EdgeS002G027082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P00LogY ^ 2) 4 1 q11EdgeS002G027082P00LogH5 q11EdgeS002G027082P00LogH4 q11EdgeS002G027082P00LogH5_exact hBridge32
theorem q11EdgeS002G027082P00LogH3_exact : hsum (q11EdgeS002G027082P00LogY ^ 2) 3 3 = q11EdgeS002G027082P00LogH3 := by
  have hBridge1 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hInt2 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167923440791 : Int) * (167923440791 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 2366946696343 * 2366946696343 := rfl
  have hBridge6 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00LogY ^ 2) = (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) := pow_two q11EdgeS002G027082P00LogY
  have hBridge8 : (q11EdgeS002G027082P00LogY ^ 2) = N3.frac (28198281967088482705681) (5602436663329041849573649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P00LogH3 = N3.frac (3119556843943021360483052010443244435882028647189455) (21751396520663119334085890615110693346625931096414293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P00LogH4 = N3.frac (61880587834323256689661268) (554641229669575143107791251) := rfl
  have hInt19 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (554641229669575143107791251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3107342360094731333440841516444384763803704442344899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28198281967088482705681 : Int) * (61880587834323256689661268 : Int) * (3107342360094731333440841516444384763803704442344899 : Int) = (1744926264041432434601499142694238868332029263508 : Int) * 5602436663329041849573649 * 554641229669575143107791251 := rfl
  have hBridge23 : ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH4) = N3.frac (1744926264041432434601499142694238868332029263508) (3107342360094731333440841516444384763803704442344899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3107342360094731333440841516444384763803704442344899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21751396520663119334085890615110693346625931096414293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3107342360094731333440841516444384763803704442344899 + (1744926264041432434601499142694238868332029263508 : Int) * 7) * (21751396520663119334085890615110693346625931096414293 : Int) = (3119556843943021360483052010443244435882028647189455 : Int) * 7 * 3107342360094731333440841516444384763803704442344899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH4)) = N3.frac (3119556843943021360483052010443244435882028647189455) (21751396520663119334085890615110693346625931096414293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21751396520663119334085890615110693346625931096414293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21751396520663119334085890615110693346625931096414293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3119556843943021360483052010443244435882028647189455 : Int) * 21751396520663119334085890615110693346625931096414293 = (3119556843943021360483052010443244435882028647189455 : Int) * 21751396520663119334085890615110693346625931096414293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH4)) = q11EdgeS002G027082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P00LogY ^ 2) 3 2 q11EdgeS002G027082P00LogH4 q11EdgeS002G027082P00LogH3 q11EdgeS002G027082P00LogH4_exact hBridge32
theorem q11EdgeS002G027082P00LogH2_exact : hsum (q11EdgeS002G027082P00LogY ^ 2) 2 4 = q11EdgeS002G027082P00LogH2 := by
  have hBridge1 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hInt2 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167923440791 : Int) * (167923440791 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 2366946696343 * 2366946696343 := rfl
  have hBridge6 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00LogY ^ 2) = (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) := pow_two q11EdgeS002G027082P00LogY
  have hBridge8 : (q11EdgeS002G027082P00LogY ^ 2) = N3.frac (28198281967088482705681) (5602436663329041849573649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P00LogH2 = N3.frac (122300652063460146367370179585189809890915760470362624870211056286947778734432) (609304106729854082855978827637904590620870453324883256736668169931373598825785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P00LogH3 = N3.frac (3119556843943021360483052010443244435882028647189455) (21751396520663119334085890615110693346625931096414293) := rfl
  have hInt19 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21751396520663119334085890615110693346625931096414293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121860821345970816571195765527580918124174090664976651347333633986274719765157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28198281967088482705681 : Int) * (3119556843943021360483052010443244435882028647189455 : Int) * (121860821345970816571195765527580918124174090664976651347333633986274719765157 : Int) = (87966143497865959234882811521778353348333961077194704575484460134611793855 : Int) * 5602436663329041849573649 * 21751396520663119334085890615110693346625931096414293 := rfl
  have hBridge23 : ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH3) = N3.frac (87966143497865959234882811521778353348333961077194704575484460134611793855) (121860821345970816571195765527580918124174090664976651347333633986274719765157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121860821345970816571195765527580918124174090664976651347333633986274719765157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (609304106729854082855978827637904590620870453324883256736668169931373598825785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 121860821345970816571195765527580918124174090664976651347333633986274719765157 + (87966143497865959234882811521778353348333961077194704575484460134611793855 : Int) * 5) * (609304106729854082855978827637904590620870453324883256736668169931373598825785 : Int) = (122300652063460146367370179585189809890915760470362624870211056286947778734432 : Int) * 5 * 121860821345970816571195765527580918124174090664976651347333633986274719765157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH3)) = N3.frac (122300652063460146367370179585189809890915760470362624870211056286947778734432) (609304106729854082855978827637904590620870453324883256736668169931373598825785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (609304106729854082855978827637904590620870453324883256736668169931373598825785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (609304106729854082855978827637904590620870453324883256736668169931373598825785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (122300652063460146367370179585189809890915760470362624870211056286947778734432 : Int) * 609304106729854082855978827637904590620870453324883256736668169931373598825785 = (122300652063460146367370179585189809890915760470362624870211056286947778734432 : Int) * 609304106729854082855978827637904590620870453324883256736668169931373598825785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH3)) = q11EdgeS002G027082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P00LogY ^ 2) 2 3 q11EdgeS002G027082P00LogH3 q11EdgeS002G027082P00LogH2 q11EdgeS002G027082P00LogH3_exact hBridge32
theorem q11EdgeS002G027082P00LogH1_exact : hsum (q11EdgeS002G027082P00LogY ^ 2) 1 5 = q11EdgeS002G027082P00LogH1 := by
  have hBridge1 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hInt2 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167923440791 : Int) * (167923440791 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 2366946696343 * 2366946696343 := rfl
  have hBridge6 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00LogY ^ 2) = (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) := pow_two q11EdgeS002G027082P00LogY
  have hBridge8 : (q11EdgeS002G027082P00LogY ^ 2) = N3.frac (28198281967088482705681) (5602436663329041849573649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P00LogH1 = N3.frac (1141311223825072931298797572339995741859237509976833219482414718492167528385352285017854672413742621347) (3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P00LogH2 = N3.frac (122300652063460146367370179585189809890915760470362624870211056286947778734432) (609304106729854082855978827637904590620870453324883256736668169931373598825785) := rfl
  have hInt19 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (609304106729854082855978827637904590620870453324883256736668169931373598825785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28198281967088482705681 : Int) * (122300652063460146367370179585189809890915760470362624870211056286947778734432 : Int) * (3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465 : Int) = (3448668271644231077535320621676106553421380590202616084777721534239995022275630072575319457316708192 : Int) * 5602436663329041849573649 * 609304106729854082855978827637904590620870453324883256736668169931373598825785 := rfl
  have hBridge23 : ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH2) = N3.frac (3448668271644231077535320621676106553421380590202616084777721534239995022275630072575319457316708192) (3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465 + (3448668271644231077535320621676106553421380590202616084777721534239995022275630072575319457316708192 : Int) * 3) * (3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465 : Int) = (1141311223825072931298797572339995741859237509976833219482414718492167528385352285017854672413742621347 : Int) * 3 * 3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH2)) = N3.frac (1141311223825072931298797572339995741859237509976833219482414718492167528385352285017854672413742621347) (3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1141311223825072931298797572339995741859237509976833219482414718492167528385352285017854672413742621347 : Int) * 3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465 = (1141311223825072931298797572339995741859237509976833219482414718492167528385352285017854672413742621347 : Int) * 3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH2)) = q11EdgeS002G027082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P00LogY ^ 2) 1 4 q11EdgeS002G027082P00LogH2 q11EdgeS002G027082P00LogH1 q11EdgeS002G027082P00LogH2_exact hBridge32
theorem q11EdgeS002G027082P00LogH0_exact : hsum (q11EdgeS002G027082P00LogY ^ 2) 0 6 = q11EdgeS002G027082P00LogH0 := by
  have hBridge1 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hInt2 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167923440791 : Int) * (167923440791 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 2366946696343 * 2366946696343 := rfl
  have hBridge6 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00LogY ^ 2) = (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) := pow_two q11EdgeS002G027082P00LogY
  have hBridge8 : (q11EdgeS002G027082P00LogY ^ 2) = N3.frac (28198281967088482705681) (5602436663329041849573649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P00LogH0 = N3.frac (19156591712887045057054015747633471754747047750746855706886064380717265255609356940688721306735907614944827303823179508780130092) (19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P00LogH1 = N3.frac (1141311223825072931298797572339995741859237509976833219482414718492167528385352285017854672413742621347) (3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465) := rfl
  have hInt19 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28198281967088482705681 : Int) * (1141311223825072931298797572339995741859237509976833219482414718492167528385352285017854672413742621347 : Int) * (19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785 : Int) = (32183015701622241106210849316106751359188681279641442925023883464960955223103164893079082021537866583317635207773332028772307 : Int) * 5602436663329041849573649 * 3413587666660286100663786755154958905917448388159891810192910990873782600089229964835838058869277739465 := rfl
  have hBridge23 : ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH1) = N3.frac (32183015701622241106210849316106751359188681279641442925023883464960955223103164893079082021537866583317635207773332028772307) (19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785 + (32183015701622241106210849316106751359188681279641442925023883464960955223103164893079082021537866583317635207773332028772307 : Int) * 1) * (19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785 : Int) = (19156591712887045057054015747633471754747047750746855706886064380717265255609356940688721306735907614944827303823179508780130092 : Int) * 1 * 19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH1)) = N3.frac (19156591712887045057054015747633471754747047750746855706886064380717265255609356940688721306735907614944827303823179508780130092) (19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19156591712887045057054015747633471754747047750746855706886064380717265255609356940688721306735907614944827303823179508780130092 : Int) * 19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785 = (19156591712887045057054015747633471754747047750746855706886064380717265255609356940688721306735907614944827303823179508780130092 : Int) * 19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P00LogY ^ 2) * q11EdgeS002G027082P00LogH1)) = q11EdgeS002G027082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P00LogY ^ 2) 0 5 q11EdgeS002G027082P00LogH1 q11EdgeS002G027082P00LogH0 q11EdgeS002G027082P00LogH1_exact hBridge32
theorem q11EdgeS002G027082P00LogP0_exact : (q11EdgeS002G027082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P00LogP0 := by
  have hBridge1 : q11EdgeS002G027082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082P00LogP1_exact : (q11EdgeS002G027082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P00LogP1 := by
  have hBridge1 : q11EdgeS002G027082P00LogP1 = N3.frac (28198281967088482705681) (5602436663329041849573649) := rfl
  have hBridge2 : q11EdgeS002G027082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hInt4 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167923440791 : Int) * (167923440791 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 2366946696343 * 2366946696343 := rfl
  have hBridge8 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P00LogY ^ 2) = (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) := pow_two q11EdgeS002G027082P00LogY
  have hBridge10 : (q11EdgeS002G027082P00LogY ^ 2) = N3.frac (28198281967088482705681) (5602436663329041849573649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28198281967088482705681 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 1 * 5602436663329041849573649 := rfl
  have hBridge15 : (q11EdgeS002G027082P00LogP0 * (q11EdgeS002G027082P00LogY ^ 2)) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28198281967088482705681 : Int) * 5602436663329041849573649 = (28198281967088482705681 : Int) * 5602436663329041849573649 := rfl
  have hBridge19 : (q11EdgeS002G027082P00LogP0 * (q11EdgeS002G027082P00LogY ^ 2)) = q11EdgeS002G027082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P00LogY ^ 2) 0 q11EdgeS002G027082P00LogP0 q11EdgeS002G027082P00LogP1 q11EdgeS002G027082P00LogP0_exact hBridge19
theorem q11EdgeS002G027082P00LogP2_exact : (q11EdgeS002G027082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P00LogP2 := by
  have hBridge1 : q11EdgeS002G027082P00LogP2 = N3.frac (795143105895427509656999650698258630469673761) (31387296566613447812533752691357421856603075175201) := rfl
  have hBridge2 : q11EdgeS002G027082P00LogP1 = N3.frac (28198281967088482705681) (5602436663329041849573649) := rfl
  have hBridge3 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hInt4 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167923440791 : Int) * (167923440791 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 2366946696343 * 2366946696343 := rfl
  have hBridge8 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P00LogY ^ 2) = (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) := pow_two q11EdgeS002G027082P00LogY
  have hBridge10 : (q11EdgeS002G027082P00LogY ^ 2) = N3.frac (28198281967088482705681) (5602436663329041849573649) := hBridge9.trans hBridge8
  have hInt11 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31387296566613447812533752691357421856603075175201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28198281967088482705681 : Int) * (28198281967088482705681 : Int) * (31387296566613447812533752691357421856603075175201 : Int) = (795143105895427509656999650698258630469673761 : Int) * 5602436663329041849573649 * 5602436663329041849573649 := rfl
  have hBridge15 : (q11EdgeS002G027082P00LogP1 * (q11EdgeS002G027082P00LogY ^ 2)) = N3.frac (795143105895427509656999650698258630469673761) (31387296566613447812533752691357421856603075175201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31387296566613447812533752691357421856603075175201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31387296566613447812533752691357421856603075175201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (795143105895427509656999650698258630469673761 : Int) * 31387296566613447812533752691357421856603075175201 = (795143105895427509656999650698258630469673761 : Int) * 31387296566613447812533752691357421856603075175201 := rfl
  have hBridge19 : (q11EdgeS002G027082P00LogP1 * (q11EdgeS002G027082P00LogY ^ 2)) = q11EdgeS002G027082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P00LogY ^ 2) 1 q11EdgeS002G027082P00LogP1 q11EdgeS002G027082P00LogP2 q11EdgeS002G027082P00LogP1_exact hBridge19
theorem q11EdgeS002G027082P00LogP3_exact : (q11EdgeS002G027082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P00LogP3 := by
  have hBridge1 : q11EdgeS002G027082P00LogP3 = N3.frac (22421669504225761346729912933910656383229372179718434169190651336241) (175845341047576935889171378827678092531275744105305413199615633457827878449) := rfl
  have hBridge2 : q11EdgeS002G027082P00LogP2 = N3.frac (795143105895427509656999650698258630469673761) (31387296566613447812533752691357421856603075175201) := rfl
  have hBridge3 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hInt4 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167923440791 : Int) * (167923440791 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 2366946696343 * 2366946696343 := rfl
  have hBridge8 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P00LogY ^ 2) = (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) := pow_two q11EdgeS002G027082P00LogY
  have hBridge10 : (q11EdgeS002G027082P00LogY ^ 2) = N3.frac (28198281967088482705681) (5602436663329041849573649) := hBridge9.trans hBridge8
  have hInt11 : (31387296566613447812533752691357421856603075175201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (175845341047576935889171378827678092531275744105305413199615633457827878449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (795143105895427509656999650698258630469673761 : Int) * (28198281967088482705681 : Int) * (175845341047576935889171378827678092531275744105305413199615633457827878449 : Int) = (22421669504225761346729912933910656383229372179718434169190651336241 : Int) * 31387296566613447812533752691357421856603075175201 * 5602436663329041849573649 := rfl
  have hBridge15 : (q11EdgeS002G027082P00LogP2 * (q11EdgeS002G027082P00LogY ^ 2)) = N3.frac (22421669504225761346729912933910656383229372179718434169190651336241) (175845341047576935889171378827678092531275744105305413199615633457827878449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (175845341047576935889171378827678092531275744105305413199615633457827878449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (175845341047576935889171378827678092531275744105305413199615633457827878449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22421669504225761346729912933910656383229372179718434169190651336241 : Int) * 175845341047576935889171378827678092531275744105305413199615633457827878449 = (22421669504225761346729912933910656383229372179718434169190651336241 : Int) * 175845341047576935889171378827678092531275744105305413199615633457827878449 := rfl
  have hBridge19 : (q11EdgeS002G027082P00LogP2 * (q11EdgeS002G027082P00LogY ^ 2)) = q11EdgeS002G027082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P00LogY ^ 2) 2 q11EdgeS002G027082P00LogP2 q11EdgeS002G027082P00LogP3 q11EdgeS002G027082P00LogP2_exact hBridge19
theorem q11EdgeS002G027082P00LogP4_exact : (q11EdgeS002G027082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P00LogP4 := by
  have hBridge1 : q11EdgeS002G027082P00LogP4 = N3.frac (632252558853027046463958799530793773758280218573192613853457806207751714026208301771885121) (985162385760544329195898053435774576022351627174571950993625105591279249665001432853055716845390401) := rfl
  have hBridge2 : q11EdgeS002G027082P00LogP3 = N3.frac (22421669504225761346729912933910656383229372179718434169190651336241) (175845341047576935889171378827678092531275744105305413199615633457827878449) := rfl
  have hBridge3 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hInt4 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167923440791 : Int) * (167923440791 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 2366946696343 * 2366946696343 := rfl
  have hBridge8 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P00LogY ^ 2) = (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) := pow_two q11EdgeS002G027082P00LogY
  have hBridge10 : (q11EdgeS002G027082P00LogY ^ 2) = N3.frac (28198281967088482705681) (5602436663329041849573649) := hBridge9.trans hBridge8
  have hInt11 : (175845341047576935889171378827678092531275744105305413199615633457827878449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (985162385760544329195898053435774576022351627174571950993625105591279249665001432853055716845390401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22421669504225761346729912933910656383229372179718434169190651336241 : Int) * (28198281967088482705681 : Int) * (985162385760544329195898053435774576022351627174571950993625105591279249665001432853055716845390401 : Int) = (632252558853027046463958799530793773758280218573192613853457806207751714026208301771885121 : Int) * 175845341047576935889171378827678092531275744105305413199615633457827878449 * 5602436663329041849573649 := rfl
  have hBridge15 : (q11EdgeS002G027082P00LogP3 * (q11EdgeS002G027082P00LogY ^ 2)) = N3.frac (632252558853027046463958799530793773758280218573192613853457806207751714026208301771885121) (985162385760544329195898053435774576022351627174571950993625105591279249665001432853055716845390401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (985162385760544329195898053435774576022351627174571950993625105591279249665001432853055716845390401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985162385760544329195898053435774576022351627174571950993625105591279249665001432853055716845390401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (632252558853027046463958799530793773758280218573192613853457806207751714026208301771885121 : Int) * 985162385760544329195898053435774576022351627174571950993625105591279249665001432853055716845390401 = (632252558853027046463958799530793773758280218573192613853457806207751714026208301771885121 : Int) * 985162385760544329195898053435774576022351627174571950993625105591279249665001432853055716845390401 := rfl
  have hBridge19 : (q11EdgeS002G027082P00LogP3 * (q11EdgeS002G027082P00LogY ^ 2)) = q11EdgeS002G027082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P00LogY ^ 2) 3 q11EdgeS002G027082P00LogP3 q11EdgeS002G027082P00LogP4 q11EdgeS002G027082P00LogP3_exact hBridge19
theorem q11EdgeS002G027082P00LogP5_exact : (q11EdgeS002G027082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P00LogP5 := by
  have hBridge1 : q11EdgeS002G027082P00LogP5 = N3.frac (17828435928950862184748972055328353309996984210705036962658289789191544403569402950892746623775993548961986072401) (5519309869317582342264878758533150073127809255257493294072450359957374978466451306145928491981059090436222126584532807143249) := rfl
  have hBridge2 : q11EdgeS002G027082P00LogP4 = N3.frac (632252558853027046463958799530793773758280218573192613853457806207751714026208301771885121) (985162385760544329195898053435774576022351627174571950993625105591279249665001432853055716845390401) := rfl
  have hBridge3 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hInt4 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167923440791 : Int) * (167923440791 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 2366946696343 * 2366946696343 := rfl
  have hBridge8 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P00LogY ^ 2) = (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) := pow_two q11EdgeS002G027082P00LogY
  have hBridge10 : (q11EdgeS002G027082P00LogY ^ 2) = N3.frac (28198281967088482705681) (5602436663329041849573649) := hBridge9.trans hBridge8
  have hInt11 : (985162385760544329195898053435774576022351627174571950993625105591279249665001432853055716845390401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5519309869317582342264878758533150073127809255257493294072450359957374978466451306145928491981059090436222126584532807143249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (632252558853027046463958799530793773758280218573192613853457806207751714026208301771885121 : Int) * (28198281967088482705681 : Int) * (5519309869317582342264878758533150073127809255257493294072450359957374978466451306145928491981059090436222126584532807143249 : Int) = (17828435928950862184748972055328353309996984210705036962658289789191544403569402950892746623775993548961986072401 : Int) * 985162385760544329195898053435774576022351627174571950993625105591279249665001432853055716845390401 * 5602436663329041849573649 := rfl
  have hBridge15 : (q11EdgeS002G027082P00LogP4 * (q11EdgeS002G027082P00LogY ^ 2)) = N3.frac (17828435928950862184748972055328353309996984210705036962658289789191544403569402950892746623775993548961986072401) (5519309869317582342264878758533150073127809255257493294072450359957374978466451306145928491981059090436222126584532807143249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5519309869317582342264878758533150073127809255257493294072450359957374978466451306145928491981059090436222126584532807143249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5519309869317582342264878758533150073127809255257493294072450359957374978466451306145928491981059090436222126584532807143249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17828435928950862184748972055328353309996984210705036962658289789191544403569402950892746623775993548961986072401 : Int) * 5519309869317582342264878758533150073127809255257493294072450359957374978466451306145928491981059090436222126584532807143249 = (17828435928950862184748972055328353309996984210705036962658289789191544403569402950892746623775993548961986072401 : Int) * 5519309869317582342264878758533150073127809255257493294072450359957374978466451306145928491981059090436222126584532807143249 := rfl
  have hBridge19 : (q11EdgeS002G027082P00LogP4 * (q11EdgeS002G027082P00LogY ^ 2)) = q11EdgeS002G027082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P00LogY ^ 2) 4 q11EdgeS002G027082P00LogP4 q11EdgeS002G027082P00LogP5 q11EdgeS002G027082P00LogP4_exact hBridge19
theorem q11EdgeS002G027082P00LogP6_exact : (q11EdgeS002G027082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P00LogP6 := by
  have hBridge1 : q11EdgeS002G027082P00LogP6 = N3.frac (502731263356727498622363086095356767346331633026850417449109123220691277706842708621510397839483468134912381107956432769468478840010081) (30921583968138646032596523463388792418098847319335548513157069690928650273651739613696311532916009649971858594780848878741381606894752719112318645601) := rfl
  have hBridge2 : q11EdgeS002G027082P00LogP5 = N3.frac (17828435928950862184748972055328353309996984210705036962658289789191544403569402950892746623775993548961986072401) (5519309869317582342264878758533150073127809255257493294072450359957374978466451306145928491981059090436222126584532807143249) := rfl
  have hBridge3 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hInt4 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167923440791 : Int) * (167923440791 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 2366946696343 * 2366946696343 := rfl
  have hBridge8 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P00LogY ^ 2) = (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) := pow_two q11EdgeS002G027082P00LogY
  have hBridge10 : (q11EdgeS002G027082P00LogY ^ 2) = N3.frac (28198281967088482705681) (5602436663329041849573649) := hBridge9.trans hBridge8
  have hInt11 : (5519309869317582342264878758533150073127809255257493294072450359957374978466451306145928491981059090436222126584532807143249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30921583968138646032596523463388792418098847319335548513157069690928650273651739613696311532916009649971858594780848878741381606894752719112318645601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17828435928950862184748972055328353309996984210705036962658289789191544403569402950892746623775993548961986072401 : Int) * (28198281967088482705681 : Int) * (30921583968138646032596523463388792418098847319335548513157069690928650273651739613696311532916009649971858594780848878741381606894752719112318645601 : Int) = (502731263356727498622363086095356767346331633026850417449109123220691277706842708621510397839483468134912381107956432769468478840010081 : Int) * 5519309869317582342264878758533150073127809255257493294072450359957374978466451306145928491981059090436222126584532807143249 * 5602436663329041849573649 := rfl
  have hBridge15 : (q11EdgeS002G027082P00LogP5 * (q11EdgeS002G027082P00LogY ^ 2)) = N3.frac (502731263356727498622363086095356767346331633026850417449109123220691277706842708621510397839483468134912381107956432769468478840010081) (30921583968138646032596523463388792418098847319335548513157069690928650273651739613696311532916009649971858594780848878741381606894752719112318645601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30921583968138646032596523463388792418098847319335548513157069690928650273651739613696311532916009649971858594780848878741381606894752719112318645601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30921583968138646032596523463388792418098847319335548513157069690928650273651739613696311532916009649971858594780848878741381606894752719112318645601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (502731263356727498622363086095356767346331633026850417449109123220691277706842708621510397839483468134912381107956432769468478840010081 : Int) * 30921583968138646032596523463388792418098847319335548513157069690928650273651739613696311532916009649971858594780848878741381606894752719112318645601 = (502731263356727498622363086095356767346331633026850417449109123220691277706842708621510397839483468134912381107956432769468478840010081 : Int) * 30921583968138646032596523463388792418098847319335548513157069690928650273651739613696311532916009649971858594780848878741381606894752719112318645601 := rfl
  have hBridge19 : (q11EdgeS002G027082P00LogP5 * (q11EdgeS002G027082P00LogY ^ 2)) = q11EdgeS002G027082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P00LogY ^ 2) 5 q11EdgeS002G027082P00LogP5 q11EdgeS002G027082P00LogP6 q11EdgeS002G027082P00LogP5_exact hBridge19
def q11EdgeS002G027082P00LogPositive : QI := ⟨((840259695239 : Rat) / 549755813888), ((105032461905 : Rat) / 68719476736)⟩
theorem q11EdgeS002G027082P00LogPositive_exact : logPos q11EdgeS002G027082P00LogArgument q11EdgeS002G027082P00LogK = q11EdgeS002G027082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082P00LogArgument q11EdgeS002G027082P00LogK q11EdgeS002G027082P00LogDown q11EdgeS002G027082P00LogUp q11EdgeS002G027082P00LogY q11EdgeS002G027082P00LogH0 q11EdgeS002G027082P00LogP6 q11EdgeS002G027082P00LogPositive
    q11EdgeS002G027082P00LogDown_exact q11EdgeS002G027082P00LogUp_exact q11EdgeS002G027082P00LogY_exact q11EdgeS002G027082P00LogH0_exact q11EdgeS002G027082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P00LogDown = N3.frac (1267435068567) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082P00LogUp = N3.frac (158429383571) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G027082P00LogY = N3.frac (167923440791) (2366946696343) := rfl
  have hBridge7 : q11EdgeS002G027082P00LogH0 = N3.frac (19156591712887045057054015747633471754747047750746855706886064380717265255609356940688721306735907614944827303823179508780130092) (19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785) := rfl
  have hBridge8 : q11EdgeS002G027082P00LogP6 = N3.frac (502731263356727498622363086095356767346331633026850417449109123220691277706842708621510397839483468134912381107956432769468478840010081) (30921583968138646032596523463388792418098847319335548513157069690928650273651739613696311532916009649971858594780848878741381606894752719112318645601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1267435068567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267435068566 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2366946696343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2366946696342 rfl
  have hInt15 : (0 : Int) * 2366946696343 ≤ (167923440791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167923440791 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G027082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45266455985316373216705272938395000134317778027151092943233911170232175632743375273469505180083672302683655547389288361094702641345344080255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (167923440791 : Int) * (19156591712887045057054015747633471754747047750746855706886064380717265255609356940688721306735907614944827303823179508780130092 : Int) * (45266455985316373216705272938395000134317778027151092943233911170232175632743375273469505180083672302683655547389288361094702641345344080255 : Int) = (3216840794256348982309159230286510892578036746154589350324702483018389774261759330855327391113167331851833734485271852176004640141239382772 : Int) * 2366946696343 * 19124408697185422815947804898317365003387859069467214263961040497252304300386253775795642224714369748361509668615406176751357785 := rfl
  have hBridge21 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogH0) = N3.frac (3216840794256348982309159230286510892578036746154589350324702483018389774261759330855327391113167331851833734485271852176004640141239382772) (45266455985316373216705272938395000134317778027151092943233911170232175632743375273469505180083672302683655547389288361094702641345344080255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (45266455985316373216705272938395000134317778027151092943233911170232175632743375273469505180083672302683655547389288361094702641345344080255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45266455985316373216705272938395000134317778027151092943233911170232175632743375273469505180083672302683655547389288361094702641345344080255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3216840794256348982309159230286510892578036746154589350324702483018389774261759330855327391113167331851833734485271852176004640141239382772 : Int) * (45266455985316373216705272938395000134317778027151092943233911170232175632743375273469505180083672302683655547389288361094702641345344080255 : Int) = (6433681588512697964618318460573021785156073492309178700649404966036779548523518661710654782226334663703667468970543704352009280282478765544 : Int) * 1 * 45266455985316373216705272938395000134317778027151092943233911170232175632743375273469505180083672302683655547389288361094702641345344080255 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogH0)) = N3.frac (6433681588512697964618318460573021785156073492309178700649404966036779548523518661710654782226334663703667468970543704352009280282478765544) (45266455985316373216705272938395000134317778027151092943233911170232175632743375273469505180083672302683655547389288361094702641345344080255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30921583968138646032596523463388792418098847319335548513157069690928650273651739613696311532916009649971858594780848878741381606894752719112318645601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (73189741019078440797839405101935186725391273063317638099096931773998184840948007977153347617720079142295198503836080595622048998322999659404818853760007179737143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (167923440791 : Int) * (502731263356727498622363086095356767346331633026850417449109123220691277706842708621510397839483468134912381107956432769468478840010081 : Int) * (73189741019078440797839405101935186725391273063317638099096931773998184840948007977153347617720079142295198503836080595622048998322999659404818853760007179737143 : Int) = (84420363536068058026433921756437677501502882169634656187729109108847674998095139836754266520589356483376294428954749017171412259031269198646614071 : Int) * 2366946696343 * 30921583968138646032596523463388792418098847319335548513157069690928650273651739613696311532916009649971858594780848878741381606894752719112318645601 := rfl
  have hBridge31 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogP6) = N3.frac (84420363536068058026433921756437677501502882169634656187729109108847674998095139836754266520589356483376294428954749017171412259031269198646614071) (73189741019078440797839405101935186725391273063317638099096931773998184840948007977153347617720079142295198503836080595622048998322999659404818853760007179737143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2366946696343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (167923440791 : Int) * (167923440791 : Int) * (5602436663329041849573649 : Int) = (28198281967088482705681 : Int) * 2366946696343 * 2366946696343 := rfl
  have hBridge36 : (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) = N3.frac (28198281967088482705681) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G027082P00LogY ^ 2) = (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogY) := pow_two q11EdgeS002G027082P00LogY
  have hBridge38 : (q11EdgeS002G027082P00LogY ^ 2) = N3.frac (28198281967088482705681) (5602436663329041849573649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5602436663329041849573649 - (28198281967088482705681 : Int) * 1) * (5602436663329041849573649 : Int) = (5574238381361953366867968 : Int) * 1 * 5602436663329041849573649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G027082P00LogY ^ 2)) = N3.frac (5574238381361953366867968) (5602436663329041849573649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (73189741019078440797839405101935186725391273063317638099096931773998184840948007977153347617720079142295198503836080595622048998322999659404818853760007179737143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5602436663329041849573649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72821361137541716064168804013750032059270515673178552876601567834316149785377913176115097351207844960662159560572906311823529931304049452760533964685341125246976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5574238381361953366867968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (84420363536068058026433921756437677501502882169634656187729109108847674998095139836754266520589356483376294428954749017171412259031269198646614071 : Int) * 5602436663329041849573649 * (72821361137541716064168804013750032059270515673178552876601567834316149785377913176115097351207844960662159560572906311823529931304049452760533964685341125246976 : Int) = (84420363536068058026433921756437677501502882169634656187729109108847674998095139836754266520589356483376294428954749017171412259031269198646614071 : Int) * 73189741019078440797839405101935186725391273063317638099096931773998184840948007977153347617720079142295198503836080595622048998322999659404818853760007179737143 * (5574238381361953366867968 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogP6) / ((1 : Rat) - (q11EdgeS002G027082P00LogY ^ 2))) = N3.frac (84420363536068058026433921756437677501502882169634656187729109108847674998095139836754266520589356483376294428954749017171412259031269198646614071) (72821361137541716064168804013750032059270515673178552876601567834316149785377913176115097351207844960662159560572906311823529931304049452760533964685341125246976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (72821361137541716064168804013750032059270515673178552876601567834316149785377913176115097351207844960662159560572906311823529931304049452760533964685341125246976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36410680568770858032084402006875016029635257836589276438300783917158074892688956588057548675603922480331079780286453155911764965652024726380266982342670562623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (84420363536068058026433921756437677501502882169634656187729109108847674998095139836754266520589356483376294428954749017171412259031269198646614071 : Int) * (36410680568770858032084402006875016029635257836589276438300783917158074892688956588057548675603922480331079780286453155911764965652024726380266982342670562623488 : Int) = (84420363536068058026433921756437677501502882169634656187729109108847674998095139836754266520589356483376294428954749017171412259031269198646614071 : Int) * 1 * 72821361137541716064168804013750032059270515673178552876601567834316149785377913176115097351207844960662159560572906311823529931304049452760533964685341125246976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogP6) / ((1 : Rat) - (q11EdgeS002G027082P00LogY ^ 2)))) = N3.frac (84420363536068058026433921756437677501502882169634656187729109108847674998095139836754266520589356483376294428954749017171412259031269198646614071) (36410680568770858032084402006875016029635257836589276438300783917158074892688956588057548675603922480331079780286453155911764965652024726380266982342670562623488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G027082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G027082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G027082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G027082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((158429383571 : Int) * 1099511627776 - (1267435068567 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G027082P00LogUp - q11EdgeS002G027082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1267435068567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1267435068567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1267435068567 : Int) = (1 : Int) * 1099511627776 * (1267435068567 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G027082P00LogUp - q11EdgeS002G027082P00LogDown) / q11EdgeS002G027082P00LogDown) = N3.frac (1) (1267435068567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (45266455985316373216705272938395000134317778027151092943233911170232175632743375273469505180083672302683655547389288361094702641345344080255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36410680568770858032084402006875016029635257836589276438300783917158074892688956588057548675603922480331079780286453155911764965652024726380266982342670562623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6433681588512697964618318460573021785156073492309178700649404966036779548523518661710654782226334663703667468970543704352009280282478765544 : Int) * 36410680568770858032084402006875016029635257836589276438300783917158074892688956588057548675603922480331079780286453155911764965652024726380266982342670562623488 - (84420363536068058026433921756437677501502882169634656187729109108847674998095139836754266520589356483376294428954749017171412259031269198646614071 : Int) * 45266455985316373216705272938395000134317778027151092943233911170232175632743375273469505180083672302683655547389288361094702641345344080255) * (42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640 : Int) = (5977145807358106229905888921669664799984420830749443504246202726449168131014819342973101597558501811093202591190958198306771317092639024111065911428141921540030427 : Int) * 45266455985316373216705272938395000134317778027151092943233911170232175632743375273469505180083672302683655547389288361094702641345344080255 * 36410680568770858032084402006875016029635257836589276438300783917158074892688956588057548675603922480331079780286453155911764965652024726380266982342670562623488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogP6) / ((1 : Rat) - (q11EdgeS002G027082P00LogY ^ 2))))) = N3.frac (5977145807358106229905888921669664799984420830749443504246202726449168131014819342973101597558501811093202591190958198306771317092639024111065911428141921540030427) (42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G027082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4010614019101175406175373489183487273619529991270123890517941038543470049005102621002814170868161245802154268858990993030365804226693015953942142925814104064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5977145807358106229905888921669664799984420830749443504246202726449168131014819342973101597558501811093202591190958198306771317092639024111065911428141921540030427 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640) * (4010614019101175406175373489183487273619529991270123890517941038543470049005102621002814170868161245802154268858990993030365804226693015953942142925814104064000000000000000000000 : Int) = (6129916643497613271717167462791565987533576648118040737296460992387716336572121771507308752514418566963871106774221601594238587611823978669454636428103127824727995364883263638251 : Int) * 42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogP6) / ((1 : Rat) - (q11EdgeS002G027082P00LogY ^ 2))))) + ((q11EdgeS002G027082P00LogK : Rat) * L2.lo)) = N3.frac (6129916643497613271717167462791565987533576648118040737296460992387716336572121771507308752514418566963871106774221601594238587611823978669454636428103127824727995364883263638251) (4010614019101175406175373489183487273619529991270123890517941038543470049005102621002814170868161245802154268858990993030365804226693015953942142925814104064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (45266455985316373216705272938395000134317778027151092943233911170232175632743375273469505180083672302683655547389288361094702641345344080255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36410680568770858032084402006875016029635257836589276438300783917158074892688956588057548675603922480331079780286453155911764965652024726380266982342670562623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6433681588512697964618318460573021785156073492309178700649404966036779548523518661710654782226334663703667468970543704352009280282478765544 : Int) * 36410680568770858032084402006875016029635257836589276438300783917158074892688956588057548675603922480331079780286453155911764965652024726380266982342670562623488 + (84420363536068058026433921756437677501502882169634656187729109108847674998095139836754266520589356483376294428954749017171412259031269198646614071 : Int) * 45266455985316373216705272938395000134317778027151092943233911170232175632743375273469505180083672302683655547389288361094702641345344080255) * (42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640 : Int) = (5977145807358301240945657238883705862343678201784471975904014582504961785256860781102347197331524713448865152604434797546902202562868690073384273659990795218534437 : Int) * 45266455985316373216705272938395000134317778027151092943233911170232175632743375273469505180083672302683655547389288361094702641345344080255 * 36410680568770858032084402006875016029635257836589276438300783917158074892688956588057548675603922480331079780286453155911764965652024726380266982342670562623488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogP6) / ((1 : Rat) - (q11EdgeS002G027082P00LogY ^ 2))))) = N3.frac (5977145807358301240945657238883705862343678201784471975904014582504961785256860781102347197331524713448865152604434797546902202562868690073384273659990795218534437) (42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1267435068567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5977145807358301240945657238883705862343678201784471975904014582504961785256860781102347197331524713448865152604434797546902202562868690073384273659990795218534437 : Int) * 1267435068567 + (1 : Int) * 42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640) * (42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640 : Int) = (5977145807391481904081701147863602091573102901228834295075940145255570174881064093412885591539133303307299194304037112402968928398237681920368477652150782305976357 : Int) * 42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640 * 1267435068567 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogP6) / ((1 : Rat) - (q11EdgeS002G027082P00LogY ^ 2))))) + ((q11EdgeS002G027082P00LogUp - q11EdgeS002G027082P00LogDown) / q11EdgeS002G027082P00LogDown)) = N3.frac (5977145807391481904081701147863602091573102901228834295075940145255570174881064093412885591539133303307299194304037112402968928398237681920368477652150782305976357) (42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G027082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4010614019101175406175373489183487273619529991270123890517941038543470049005102621002814170868161245802154268858990993030365804226693015953942142925814104064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5977145807391481904081701147863602091573102901228834295075940145255570174881064093412885591539133303307299194304037112402968928398237681920368477652150782305976357 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640) * (4010614019101175406175373489183487273619529991270123890517941038543470049005102621002814170868161245802154268858990993030365804226693015953942142925814104064000000000000000000000 : Int) = (6129916643500796224050610236449154753025328990257787601411050193781694767552682032402887055563767682519873679840334498992783128550970055310485781838132065916376511707924833252629 : Int) * 42054336056930341027057484317940643514228722801260614286237405424317576501055744859206468720322530464782397146230853395078088535328088558969208364605784499830128640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogP6) / ((1 : Rat) - (q11EdgeS002G027082P00LogY ^ 2))))) + ((q11EdgeS002G027082P00LogUp - q11EdgeS002G027082P00LogDown) / q11EdgeS002G027082P00LogDown)) + ((q11EdgeS002G027082P00LogK : Rat) * L2.hi)) = N3.frac (6129916643500796224050610236449154753025328990257787601411050193781694767552682032402887055563767682519873679840334498992783128550970055310485781838132065916376511707924833252629) (4010614019101175406175373489183487273619529991270123890517941038543470049005102621002814170868161245802154268858990993030365804226693015953942142925814104064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4010614019101175406175373489183487273619529991270123890517941038543470049005102621002814170868161245802154268858990993030365804226693015953942142925814104064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1680519390478 : Int) * 4010614019101175406175373489183487273619529991270123890517941038543470049005102621002814170868161245802154268858990993030365804226693015953942142925814104064000000000000000000000 ≤ (6129916643497613271717167462791565987533576648118040737296460992387716336572121771507308752514418566963871106774221601594238587611823978669454636428103127824727995364883263638251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 825911357481046481304472991597234021419676511954741407691742470657242052600272008077010580585750709341813546740738663971347902702390198287658732994733505488180271112709027659776 rfl
  have hInt114 : (6129916643497613271717167462791565987533576648118040737296460992387716336572121771507308752514418566963871106774221601594238587611823978669454636428103127824727995364883263638251 : Int) * 1099511627776 < ((1680519390478 : Int)+1) * 4010614019101175406175373489183487273619529991270123890517941038543470049005102621002814170868161245802154268858990993030365804226693015953942142925814104064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3184702661620128924870900497586253252199853479315382482826198567886227996404830612925803590282410536460340722118252329059017901524302817666283409931080598575819728887290972340223 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogP6) / ((1 : Rat) - (q11EdgeS002G027082P00LogY ^ 2))))) + ((q11EdgeS002G027082P00LogK : Rat) * L2.lo))) = N3.frac (1680519390478) 1099511627776 := root129_rdn_cert (1680519390478 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4010614019101175406175373489183487273619529991270123890517941038543470049005102621002814170868161245802154268858990993030365804226693015953942142925814104064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1680519390480 : Int)-1) * 4010614019101175406175373489183487273619529991270123890517941038543470049005102621002814170868161245802154268858990993030365804226693015953942142925814104064000000000000000000000 < (6129916643500796224050610236449154753025328990257787601411050193781694767552682032402887055563767682519873679840334498992783128550970055310485781838132065916376511707924833252629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314990439656952661528856303460701556533699951908071331418914364184052273351708933731866912003901863105826361543131692180156585499902303228385266482110677017155288651484421423103 rfl
  have hInt118 : (6129916643500796224050610236449154753025328990257787601411050193781694767552682032402887055563767682519873679840334498992783128550970055310485781838132065916376511707924833252629 : Int) * 1099511627776 ≤ (1680519390480 : Int) * 4010614019101175406175373489183487273619529991270123890517941038543470049005102621002814170868161245802154268858990993030365804226693015953942142925814104064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3695623579444222744646517185722785717085830039362052559099026674359417775653393687270947258864259382696327907315859300850209218726790712725556876443703427046844711348515578576896 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogP6) / ((1 : Rat) - (q11EdgeS002G027082P00LogY ^ 2))))) + ((q11EdgeS002G027082P00LogUp - q11EdgeS002G027082P00LogDown) / q11EdgeS002G027082P00LogDown)) + ((q11EdgeS002G027082P00LogK : Rat) * L2.hi))) = N3.frac (1680519390480) 1099511627776 := root129_rup_cert (1680519390480 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G027082P00LogPositive.lo = N3.frac (840259695239) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G027082P00LogPositive.hi = N3.frac (105032461905) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1680519390478 : Int) * 549755813888 = (840259695239 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogP6) / ((1 : Rat) - (q11EdgeS002G027082P00LogY ^ 2))))) + ((q11EdgeS002G027082P00LogK : Rat) * L2.lo))) = q11EdgeS002G027082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1680519390480 : Int) * 68719476736 = (105032461905 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P00LogY * q11EdgeS002G027082P00LogP6) / ((1 : Rat) - (q11EdgeS002G027082P00LogY ^ 2))))) + ((q11EdgeS002G027082P00LogUp - q11EdgeS002G027082P00LogDown) / q11EdgeS002G027082P00LogDown)) + ((q11EdgeS002G027082P00LogK : Rat) * L2.hi))) = q11EdgeS002G027082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G027082P00LogValue : QI := ⟨((840259695239 : Rat) / 549755813888), ((105032461905 : Rat) / 68719476736)⟩
theorem q11EdgeS002G027082P00LogValue_exact : logI q11EdgeS002G027082P00LogArgument = q11EdgeS002G027082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082P00LogArgument q11EdgeS002G027082P00LogK q11EdgeS002G027082P00LogPositive q11EdgeS002G027082P00LogValue q11EdgeS002G027082P00LogK_exact q11EdgeS002G027082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P00LogArgument = N3.frac (116852356676528052964466519057433616925771121) (25342624660862329788976982382332178025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt7 : (0 : Int) * 25342624660862329788976982382332178025000000 < (116852356676528052964466519057433616925771121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116852356676528052964466519057433616925771120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P00LogPositive.lo = N3.frac (840259695239) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G027082P00LogPositive.hi = N3.frac (105032461905) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G027082P00LogValue.lo = N3.frac (840259695239) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G027082P00LogValue.hi = N3.frac (105032461905) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (840259695239 : Int) * 549755813888 = (840259695239 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G027082P00LogPositive.lo = q11EdgeS002G027082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105032461905 : Int) * 68719476736 = (105032461905 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G027082P00LogPositive.hi = q11EdgeS002G027082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082P00AtanMagnitude : Rat := ((1196481646890462751471 : Rat) / 105134941950000000000)
def q11EdgeS002G027082P00AtanReduced : Rat := ((105134941950000000000 : Rat) / 1196481646890462751471)
def q11EdgeS002G027082P00AtanRatio : Rat := ((105134941950000000000 : Rat) / 1196481646890462751471)
def q11EdgeS002G027082P00AtanDown : Rat := ((96614178295 : Rat) / 1099511627776)
def q11EdgeS002G027082P00AtanUp : Rat := ((12076772287 : Rat) / 137438953472)
def q11EdgeS002G027082P00AtanIndex : Nat := 0
theorem q11EdgeS002G027082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082P00AtanArgument = q11EdgeS002G027082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082P00AtanArgument = N3.frac (1196481646890462751471) (105134941950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (105134941950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105134941949999999999 rfl
  have hInt5 : (0 : Int) * 105134941950000000000 ≤ (1196481646890462751471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1196481646890462751471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082P00AtanMagnitude = N3.frac (1196481646890462751471) (105134941950000000000) := rfl
  have hInt8 : (105134941950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105134941950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1196481646890462751471 : Int) * 105134941950000000000 = (1196481646890462751471 : Int) * 105134941950000000000 := rfl
  have hBridge11 : q11EdgeS002G027082P00AtanArgument = q11EdgeS002G027082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082P00AtanMagnitude = q11EdgeS002G027082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G027082P00AtanMagnitude = N3.frac (1196481646890462751471) (105134941950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (105134941950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105134941949999999999 rfl
  have hInt5 : (1 : Int) * 105134941950000000000 < (1196481646890462751471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1091346704940462751470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (105134941950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1196481646890462751471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1196481646890462751471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 105134941950000000000 * (1196481646890462751471 : Int) = (105134941950000000000 : Int) * 1 * (1196481646890462751471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082P00AtanMagnitude) = N3.frac (105134941950000000000) (1196481646890462751471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082P00AtanReduced = N3.frac (105134941950000000000) (1196481646890462751471) := rfl
  have hInt14 : (1196481646890462751471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1196481646890462751471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (105134941950000000000 : Int) * 1196481646890462751471 = (105134941950000000000 : Int) * 1196481646890462751471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082P00AtanMagnitude) = q11EdgeS002G027082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082P00AtanIndex_exact : atIdx q11EdgeS002G027082P00AtanReduced = q11EdgeS002G027082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G027082P00AtanReduced = N3.frac (105134941950000000000) (1196481646890462751471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1196481646890462751471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196481646890462751470 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (105134941950000000000 : Int) * 8 < (1 : Int) * 1196481646890462751471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355402111290462751470 rfl
  have hBridge13 : q11EdgeS002G027082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G027082P00AtanIndex]
theorem q11EdgeS002G027082P00AtanRatio_exact : (q11EdgeS002G027082P00AtanReduced - (q11EdgeS002G027082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082P00AtanReduced * ((q11EdgeS002G027082P00AtanIndex : Rat) / 4)) = q11EdgeS002G027082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G027082P00AtanReduced = N3.frac (105134941950000000000) (1196481646890462751471) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G027082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G027082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G027082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1196481646890462751471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1196481646890462751471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((105134941950000000000 : Int) * 1 - (0 : Int) * 1196481646890462751471) * (1196481646890462751471 : Int) = (105134941950000000000 : Int) * 1196481646890462751471 * 1 := rfl
  have hBridge16 : (q11EdgeS002G027082P00AtanReduced - ((q11EdgeS002G027082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (105134941950000000000) (1196481646890462751471) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1196481646890462751471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (105134941950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1196481646890462751471 * 1 := rfl
  have hBridge22 : (q11EdgeS002G027082P00AtanReduced * ((q11EdgeS002G027082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082P00AtanReduced * ((q11EdgeS002G027082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1196481646890462751471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1196481646890462751471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (105134941950000000000 : Int) * 1 * (1196481646890462751471 : Int) = (105134941950000000000 : Int) * 1196481646890462751471 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P00AtanReduced - ((q11EdgeS002G027082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P00AtanReduced * ((q11EdgeS002G027082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (105134941950000000000) (1196481646890462751471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082P00AtanRatio = N3.frac (105134941950000000000) (1196481646890462751471) := rfl
  have hInt35 : (1196481646890462751471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1196481646890462751471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (105134941950000000000 : Int) * 1196481646890462751471 = (105134941950000000000 : Int) * 1196481646890462751471 := rfl
  have hBridge38 : ((q11EdgeS002G027082P00AtanReduced - ((q11EdgeS002G027082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P00AtanReduced * ((q11EdgeS002G027082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082P00AtanDown_exact : rdn q11EdgeS002G027082P00AtanRatio = q11EdgeS002G027082P00AtanDown := by
  have hBridge1 : q11EdgeS002G027082P00AtanRatio = N3.frac (105134941950000000000) (1196481646890462751471) := rfl
  have hInt2 : 0 < (1196481646890462751471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96614178295 : Int) * 1196481646890462751471 ≤ (105134941950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209366997524532478055 rfl
  have hInt4 : (105134941950000000000 : Int) * 1099511627776 < ((96614178295 : Int)+1) * 1196481646890462751471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 987114649365930273415 rfl
  have hBridge5 : (rdn q11EdgeS002G027082P00AtanRatio) = N3.frac (96614178295) 1099511627776 := root129_rdn_cert (96614178295 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96614178295 : Int) * 1099511627776 = (96614178295 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082P00AtanRatio) = q11EdgeS002G027082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082P00AtanUp_exact : rup q11EdgeS002G027082P00AtanRatio = q11EdgeS002G027082P00AtanUp := by
  have hBridge1 : q11EdgeS002G027082P00AtanRatio = N3.frac (105134941950000000000) (1196481646890462751471) := rfl
  have hInt2 : 0 < (1196481646890462751471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96614178296 : Int)-1) * 1196481646890462751471 < (105134941950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209366997524532478054 rfl
  have hInt4 : (105134941950000000000 : Int) * 1099511627776 ≤ (96614178296 : Int) * 1196481646890462751471 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 987114649365930273416 rfl
  have hBridge5 : (rup q11EdgeS002G027082P00AtanRatio) = N3.frac (96614178296) 1099511627776 := root129_rup_cert (96614178296 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P00AtanUp = N3.frac (12076772287) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96614178296 : Int) * 137438953472 = (12076772287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082P00AtanRatio) = q11EdgeS002G027082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082P00AtanH0 : Rat := ((1784914720421099354951319552152596388644441999692474949753647297958968879607582365484897979701987130102008234583682725587793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G027082P00AtanH1 : Rat := ((491139706718769167323712318956132697786300720995362908150158728152050654213621753995455910136539391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G027082P00AtanH2 : Rat := ((1217712476291495005335167481639455867969009947160126246143103599673440139893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G027082P00AtanH3 : Rat := ((143825246609980108127614117327132696810027754391199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G027082P00AtanH4 : Rat := ((13214175320732358479804711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G027082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P00AtanP1 : Rat := ((9334299447618049107025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G027082P00AtanP2 : Rat := ((87129146177802616685226587329044399904350625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G027082P00AtanP3 : Rat := ((813289541038895219591105106294209006874130963039065274193750640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G027082P00AtanP4 : Rat := ((7591488113672896328312057241061735148745673430528393156582827548547967594648802937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G027082P00AtanP5 : Rat := ((70861223306055901785898001617333568295176092817803092171860013360441797138533882629615766108232872318369140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G027082P00AtanP6 : Rat := ((661439877563256831578200997268587194789523953603230510795854668810886327796628625201342417783499625290629263514921623242597900390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G027082P00AtanH6_exact : hsum (-q11EdgeS002G027082P00AtanDown ^ 2) 6 0 = q11EdgeS002G027082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96614178295 : Int) * (96614178295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334299447618049107025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00AtanDown ^ 2) = (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) := pow_two q11EdgeS002G027082P00AtanDown
  have hBridge8 : (q11EdgeS002G027082P00AtanDown ^ 2) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P00AtanDown ^ 2)) = N3.frac (-9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082P00AtanH5_exact : hsum (-q11EdgeS002G027082P00AtanDown ^ 2) 5 1 = q11EdgeS002G027082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96614178295 : Int) * (96614178295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334299447618049107025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00AtanDown ^ 2) = (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) := pow_two q11EdgeS002G027082P00AtanDown
  have hBridge8 : (q11EdgeS002G027082P00AtanDown ^ 2) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P00AtanDown ^ 2)) = N3.frac (-9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9334299447618049107025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH6)) = q11EdgeS002G027082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P00AtanDown ^ 2) 5 0 q11EdgeS002G027082P00AtanH6 q11EdgeS002G027082P00AtanH5 q11EdgeS002G027082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8913e372d51f7321 : q11EdgeS002G027082P00AtanH4 = N3.frac (13214175320732358479804711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P00AtanH4_exact : hsum (-q11EdgeS002G027082P00AtanDown ^ 2) 4 2 = q11EdgeS002G027082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96614178295 : Int) * (96614178295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334299447618049107025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00AtanDown ^ 2) = (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) := pow_two q11EdgeS002G027082P00AtanDown
  have hBridge8 : (q11EdgeS002G027082P00AtanDown ^ 2) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P00AtanDown ^ 2)) = N3.frac (-9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P00AtanH4 = N3.frac (13214175320732358479804711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8913e372d51f7321
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9334299447618049107025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9334299447618049107025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH5) = N3.frac (-9334299447618049107025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9334299447618049107025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13214175320732358479804711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH5)) = N3.frac (13214175320732358479804711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13214175320732358479804711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13214175320732358479804711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH5)) = q11EdgeS002G027082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P00AtanDown ^ 2) 4 1 q11EdgeS002G027082P00AtanH5 q11EdgeS002G027082P00AtanH4 q11EdgeS002G027082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_71bc9b265056c701 : q11EdgeS002G027082P00AtanH3 = N3.frac (143825246609980108127614117327132696810027754391199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P00AtanH3_exact : hsum (-q11EdgeS002G027082P00AtanDown ^ 2) 3 3 = q11EdgeS002G027082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96614178295 : Int) * (96614178295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334299447618049107025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00AtanDown ^ 2) = (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) := pow_two q11EdgeS002G027082P00AtanDown
  have hBridge8 : (q11EdgeS002G027082P00AtanDown ^ 2) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P00AtanDown ^ 2)) = N3.frac (-9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P00AtanH3 = N3.frac (143825246609980108127614117327132696810027754391199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71bc9b265056c701
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P00AtanH4 = N3.frac (13214175320732358479804711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8913e372d51f7321
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9334299447618049107025 : Int) * (13214175320732358479804711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-123345069397040110650097301682760305129938194775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH4) = N3.frac (-123345069397040110650097301682760305129938194775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-123345069397040110650097301682760305129938194775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143825246609980108127614117327132696810027754391199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH4)) = N3.frac (143825246609980108127614117327132696810027754391199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143825246609980108127614117327132696810027754391199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143825246609980108127614117327132696810027754391199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH4)) = q11EdgeS002G027082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P00AtanDown ^ 2) 3 2 q11EdgeS002G027082P00AtanH4 q11EdgeS002G027082P00AtanH3 q11EdgeS002G027082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7ccde08dfe590604 : q11EdgeS002G027082P00AtanH2 = N3.frac (1217712476291495005335167481639455867969009947160126246143103599673440139893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P00AtanH2_exact : hsum (-q11EdgeS002G027082P00AtanDown ^ 2) 2 4 = q11EdgeS002G027082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96614178295 : Int) * (96614178295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334299447618049107025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00AtanDown ^ 2) = (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) := pow_two q11EdgeS002G027082P00AtanDown
  have hBridge8 : (q11EdgeS002G027082P00AtanDown ^ 2) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P00AtanDown ^ 2)) = N3.frac (-9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P00AtanH2 = N3.frac (1217712476291495005335167481639455867969009947160126246143103599673440139893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ccde08dfe590604
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P00AtanH3 = N3.frac (143825246609980108127614117327132696810027754391199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71bc9b265056c701
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9334299447618049107025 : Int) * (143825246609980108127614117327132696810027754391199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1342507919985067013211537275077332699887278674935538367033899564469072975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH3) = N3.frac (-1342507919985067013211537275077332699887278674935538367033899564469072975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1342507919985067013211537275077332699887278674935538367033899564469072975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217712476291495005335167481639455867969009947160126246143103599673440139893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH3)) = N3.frac (1217712476291495005335167481639455867969009947160126246143103599673440139893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217712476291495005335167481639455867969009947160126246143103599673440139893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217712476291495005335167481639455867969009947160126246143103599673440139893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH3)) = q11EdgeS002G027082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P00AtanDown ^ 2) 2 3 q11EdgeS002G027082P00AtanH3 q11EdgeS002G027082P00AtanH2 q11EdgeS002G027082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_96aee59ed64571e7 : q11EdgeS002G027082P00AtanH1 = N3.frac (491139706718769167323712318956132697786300720995362908150158728152050654213621753995455910136539391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P00AtanH1_exact : hsum (-q11EdgeS002G027082P00AtanDown ^ 2) 1 5 = q11EdgeS002G027082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96614178295 : Int) * (96614178295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334299447618049107025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00AtanDown ^ 2) = (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) := pow_two q11EdgeS002G027082P00AtanDown
  have hBridge8 : (q11EdgeS002G027082P00AtanDown ^ 2) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P00AtanDown ^ 2)) = N3.frac (-9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P00AtanH1 = N3.frac (491139706718769167323712318956132697786300720995362908150158728152050654213621753995455910136539391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_96aee59ed64571e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P00AtanH2 = N3.frac (1217712476291495005335167481639455867969009947160126246143103599673440139893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ccde08dfe590604
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9334299447618049107025 : Int) * (1217712476291495005335167481639455867969009947160126246143103599673440139893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2273298578961061709537695169033840686924023669023881707607883254882102441706213059848331945809665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH2) = N3.frac (-2273298578961061709537695169033840686924023669023881707607883254882102441706213059848331945809665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2273298578961061709537695169033840686924023669023881707607883254882102441706213059848331945809665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491139706718769167323712318956132697786300720995362908150158728152050654213621753995455910136539391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH2)) = N3.frac (491139706718769167323712318956132697786300720995362908150158728152050654213621753995455910136539391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491139706718769167323712318956132697786300720995362908150158728152050654213621753995455910136539391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491139706718769167323712318956132697786300720995362908150158728152050654213621753995455910136539391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH2)) = q11EdgeS002G027082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P00AtanDown ^ 2) 1 4 q11EdgeS002G027082P00AtanH2 q11EdgeS002G027082P00AtanH1 q11EdgeS002G027082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0343fb849cc63239 : q11EdgeS002G027082P00AtanH0 = N3.frac (1784914720421099354951319552152596388644441999692474949753647297958968879607582365484897979701987130102008234583682725587793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P00AtanH0_exact : hsum (-q11EdgeS002G027082P00AtanDown ^ 2) 0 6 = q11EdgeS002G027082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96614178295 : Int) * (96614178295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334299447618049107025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P00AtanDown ^ 2) = (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) := pow_two q11EdgeS002G027082P00AtanDown
  have hBridge8 : (q11EdgeS002G027082P00AtanDown ^ 2) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P00AtanDown ^ 2)) = N3.frac (-9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P00AtanH0 = N3.frac (1784914720421099354951319552152596388644441999692474949753647297958968879607582365484897979701987130102008234583682725587793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0343fb849cc63239
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P00AtanH1 = N3.frac (491139706718769167323712318956132697786300720995362908150158728152050654213621753995455910136539391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_96aee59ed64571e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9334299447618049107025 : Int) * (491139706718769167323712318956132697786300720995362908150158728152050654213621753995455910136539391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-4584445093128297680232434045490840266044114738176944637999636123699922450088582393446250121148387083072663593431287321775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH1) = N3.frac (-4584445093128297680232434045490840266044114738176944637999636123699922450088582393446250121148387083072663593431287321775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-4584445093128297680232434045490840266044114738176944637999636123699922450088582393446250121148387083072663593431287321775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1784914720421099354951319552152596388644441999692474949753647297958968879607582365484897979701987130102008234583682725587793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH1)) = N3.frac (1784914720421099354951319552152596388644441999692474949753647297958968879607582365484897979701987130102008234583682725587793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1784914720421099354951319552152596388644441999692474949753647297958968879607582365484897979701987130102008234583682725587793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1784914720421099354951319552152596388644441999692474949753647297958968879607582365484897979701987130102008234583682725587793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P00AtanDown ^ 2)) * q11EdgeS002G027082P00AtanH1)) = q11EdgeS002G027082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P00AtanDown ^ 2) 0 5 q11EdgeS002G027082P00AtanH1 q11EdgeS002G027082P00AtanH0 q11EdgeS002G027082P00AtanH1_exact hBridge33
theorem q11EdgeS002G027082P00AtanP0_exact : (q11EdgeS002G027082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G027082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c1eef6b78d12b14a : q11EdgeS002G027082P00AtanP1 = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P00AtanP1_exact : (q11EdgeS002G027082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G027082P00AtanP1 = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c1eef6b78d12b14a
  have hBridge2 : q11EdgeS002G027082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96614178295 : Int) * (96614178295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334299447618049107025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P00AtanDown ^ 2) = (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) := pow_two q11EdgeS002G027082P00AtanDown
  have hBridge10 : (q11EdgeS002G027082P00AtanDown ^ 2) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9334299447618049107025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334299447618049107025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P00AtanP0 * (q11EdgeS002G027082P00AtanDown ^ 2)) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9334299447618049107025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9334299447618049107025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P00AtanP0 * (q11EdgeS002G027082P00AtanDown ^ 2)) = q11EdgeS002G027082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P00AtanDown ^ 2) 0 q11EdgeS002G027082P00AtanP0 q11EdgeS002G027082P00AtanP1 q11EdgeS002G027082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ce4d1fbf2476c892 : q11EdgeS002G027082P00AtanP2 = N3.frac (87129146177802616685226587329044399904350625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P00AtanP2_exact : (q11EdgeS002G027082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G027082P00AtanP2 = N3.frac (87129146177802616685226587329044399904350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ce4d1fbf2476c892
  have hBridge2 : q11EdgeS002G027082P00AtanP1 = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c1eef6b78d12b14a
  have hBridge3 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96614178295 : Int) * (96614178295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334299447618049107025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P00AtanDown ^ 2) = (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) := pow_two q11EdgeS002G027082P00AtanDown
  have hBridge10 : (q11EdgeS002G027082P00AtanDown ^ 2) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9334299447618049107025 : Int) * (9334299447618049107025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (87129146177802616685226587329044399904350625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P00AtanP1 * (q11EdgeS002G027082P00AtanDown ^ 2)) = N3.frac (87129146177802616685226587329044399904350625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87129146177802616685226587329044399904350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (87129146177802616685226587329044399904350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P00AtanP1 * (q11EdgeS002G027082P00AtanDown ^ 2)) = q11EdgeS002G027082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P00AtanDown ^ 2) 1 q11EdgeS002G027082P00AtanP1 q11EdgeS002G027082P00AtanP2 q11EdgeS002G027082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7af08dd80d6d61ad : q11EdgeS002G027082P00AtanP3 = N3.frac (813289541038895219591105106294209006874130963039065274193750640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P00AtanP3_exact : (q11EdgeS002G027082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G027082P00AtanP3 = N3.frac (813289541038895219591105106294209006874130963039065274193750640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7af08dd80d6d61ad
  have hBridge2 : q11EdgeS002G027082P00AtanP2 = N3.frac (87129146177802616685226587329044399904350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ce4d1fbf2476c892
  have hBridge3 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96614178295 : Int) * (96614178295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334299447618049107025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P00AtanDown ^ 2) = (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) := pow_two q11EdgeS002G027082P00AtanDown
  have hBridge10 : (q11EdgeS002G027082P00AtanDown ^ 2) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87129146177802616685226587329044399904350625 : Int) * (9334299447618049107025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (813289541038895219591105106294209006874130963039065274193750640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P00AtanP2 * (q11EdgeS002G027082P00AtanDown ^ 2)) = N3.frac (813289541038895219591105106294209006874130963039065274193750640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (813289541038895219591105106294209006874130963039065274193750640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (813289541038895219591105106294209006874130963039065274193750640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P00AtanP2 * (q11EdgeS002G027082P00AtanDown ^ 2)) = q11EdgeS002G027082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P00AtanDown ^ 2) 2 q11EdgeS002G027082P00AtanP2 q11EdgeS002G027082P00AtanP3 q11EdgeS002G027082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5b7ad7903dbeb479 : q11EdgeS002G027082P00AtanP4 = N3.frac (7591488113672896328312057241061735148745673430528393156582827548547967594648802937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P00AtanP4_exact : (q11EdgeS002G027082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G027082P00AtanP4 = N3.frac (7591488113672896328312057241061735148745673430528393156582827548547967594648802937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b7ad7903dbeb479
  have hBridge2 : q11EdgeS002G027082P00AtanP3 = N3.frac (813289541038895219591105106294209006874130963039065274193750640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7af08dd80d6d61ad
  have hBridge3 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96614178295 : Int) * (96614178295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334299447618049107025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P00AtanDown ^ 2) = (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) := pow_two q11EdgeS002G027082P00AtanDown
  have hBridge10 : (q11EdgeS002G027082P00AtanDown ^ 2) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (813289541038895219591105106294209006874130963039065274193750640625 : Int) * (9334299447618049107025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7591488113672896328312057241061735148745673430528393156582827548547967594648802937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P00AtanP3 * (q11EdgeS002G027082P00AtanDown ^ 2)) = N3.frac (7591488113672896328312057241061735148745673430528393156582827548547967594648802937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7591488113672896328312057241061735148745673430528393156582827548547967594648802937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7591488113672896328312057241061735148745673430528393156582827548547967594648802937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P00AtanP3 * (q11EdgeS002G027082P00AtanDown ^ 2)) = q11EdgeS002G027082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P00AtanDown ^ 2) 3 q11EdgeS002G027082P00AtanP3 q11EdgeS002G027082P00AtanP4 q11EdgeS002G027082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fb625a1c3b957c42 : q11EdgeS002G027082P00AtanP5 = N3.frac (70861223306055901785898001617333568295176092817803092171860013360441797138533882629615766108232872318369140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P00AtanP5_exact : (q11EdgeS002G027082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G027082P00AtanP5 = N3.frac (70861223306055901785898001617333568295176092817803092171860013360441797138533882629615766108232872318369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fb625a1c3b957c42
  have hBridge2 : q11EdgeS002G027082P00AtanP4 = N3.frac (7591488113672896328312057241061735148745673430528393156582827548547967594648802937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b7ad7903dbeb479
  have hBridge3 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96614178295 : Int) * (96614178295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334299447618049107025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P00AtanDown ^ 2) = (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) := pow_two q11EdgeS002G027082P00AtanDown
  have hBridge10 : (q11EdgeS002G027082P00AtanDown ^ 2) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7591488113672896328312057241061735148745673430528393156582827548547967594648802937890625 : Int) * (9334299447618049107025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (70861223306055901785898001617333568295176092817803092171860013360441797138533882629615766108232872318369140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P00AtanP4 * (q11EdgeS002G027082P00AtanDown ^ 2)) = N3.frac (70861223306055901785898001617333568295176092817803092171860013360441797138533882629615766108232872318369140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70861223306055901785898001617333568295176092817803092171860013360441797138533882629615766108232872318369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (70861223306055901785898001617333568295176092817803092171860013360441797138533882629615766108232872318369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P00AtanP4 * (q11EdgeS002G027082P00AtanDown ^ 2)) = q11EdgeS002G027082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P00AtanDown ^ 2) 4 q11EdgeS002G027082P00AtanP4 q11EdgeS002G027082P00AtanP5 q11EdgeS002G027082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_426999b047ac646d : q11EdgeS002G027082P00AtanP6 = N3.frac (661439877563256831578200997268587194789523953603230510795854668810886327796628625201342417783499625290629263514921623242597900390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P00AtanP6_exact : (q11EdgeS002G027082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G027082P00AtanP6 = N3.frac (661439877563256831578200997268587194789523953603230510795854668810886327796628625201342417783499625290629263514921623242597900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_426999b047ac646d
  have hBridge2 : q11EdgeS002G027082P00AtanP5 = N3.frac (70861223306055901785898001617333568295176092817803092171860013360441797138533882629615766108232872318369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fb625a1c3b957c42
  have hBridge3 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96614178295 : Int) * (96614178295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334299447618049107025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P00AtanDown ^ 2) = (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanDown) := pow_two q11EdgeS002G027082P00AtanDown
  have hBridge10 : (q11EdgeS002G027082P00AtanDown ^ 2) = N3.frac (9334299447618049107025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70861223306055901785898001617333568295176092817803092171860013360441797138533882629615766108232872318369140625 : Int) * (9334299447618049107025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (661439877563256831578200997268587194789523953603230510795854668810886327796628625201342417783499625290629263514921623242597900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P00AtanP5 * (q11EdgeS002G027082P00AtanDown ^ 2)) = N3.frac (661439877563256831578200997268587194789523953603230510795854668810886327796628625201342417783499625290629263514921623242597900390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (661439877563256831578200997268587194789523953603230510795854668810886327796628625201342417783499625290629263514921623242597900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (661439877563256831578200997268587194789523953603230510795854668810886327796628625201342417783499625290629263514921623242597900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P00AtanP5 * (q11EdgeS002G027082P00AtanDown ^ 2)) = q11EdgeS002G027082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P00AtanDown ^ 2) 5 q11EdgeS002G027082P00AtanP5 q11EdgeS002G027082P00AtanP6 q11EdgeS002G027082P00AtanP5_exact hBridge19
def q11EdgeS002G027082P00AtanSeries : QI := ⟨((2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405 : Rat) / (9009 * 2 ^ 520)), ((2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G027082P00AtanShifted : QI := ⟨((2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405 : Rat) / (9009 * 2 ^ 520)), ((2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G027082P00AtanPositive : QI := ⟨((4373809782297827077334274577740129345619236293387811916449866121522539532876639533331768577166622059793970765876065670860827840346274722660139955047164669697538250578509280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4373809782300517621886142325437217862947676266777080662431549880587447117010078069977343750023061245812774525595086995674565143320313379020678803063292114312864435666875468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G027082P00AtanValue : QI := ⟨((815371079907 : Rat) / 549755813888), ((203842769977 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_3e2b294398440814 : q11EdgeS002G027082P00AtanSeries.lo = N3.frac (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_629a91b7e13cd645 : q11EdgeS002G027082P00AtanSeries.hi = N3.frac (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P00AtanSeries_exact : atser q11EdgeS002G027082P00AtanRatio = q11EdgeS002G027082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082P00AtanRatio q11EdgeS002G027082P00AtanDown q11EdgeS002G027082P00AtanUp q11EdgeS002G027082P00AtanH0 q11EdgeS002G027082P00AtanP6 q11EdgeS002G027082P00AtanSeries
    q11EdgeS002G027082P00AtanDown_exact q11EdgeS002G027082P00AtanUp_exact q11EdgeS002G027082P00AtanH0_exact q11EdgeS002G027082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P00AtanDown = N3.frac (96614178295) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082P00AtanUp = N3.frac (12076772287) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G027082P00AtanH0 = N3.frac (1784914720421099354951319552152596388644441999692474949753647297958968879607582365484897979701987130102008234583682725587793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0343fb849cc63239
  have hBridge7 : q11EdgeS002G027082P00AtanP6 = N3.frac (661439877563256831578200997268587194789523953603230510795854668810886327796628625201342417783499625290629263514921623242597900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_426999b047ac646d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (96614178295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96614178295 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G027082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (96614178295 : Int) * (1784914720421099354951319552152596388644441999692474949753647297958968879607582365484897979701987130102008234583682725587793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (172448069040134170559176278257190498539667232719075109965320046371552808928763352292855787540813075553470785113626107947650591577552935 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanH0) = N3.frac (172448069040134170559176278257190498539667232719075109965320046371552808928763352292855787540813075553470785113626107947650591577552935) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (96614178295 : Int) * (661439877563256831578200997268587194789523953603230510795854668810886327796628625201342417783499625290629263514921623242597900390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (63904470262319465666973097385454091240148962251595820258014625319403147310721292495103226625081411506894546857975176100911169587332493896484375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanP6) = N3.frac (63904470262319465666973097385454091240148962251595820258014625319403147310721292495103226625081411506894546857975176100911169587332493896484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (63904470262319465666973097385454091240148962251595820258014625319403147310721292495103226625081411506894546857975176100911169587332493896484375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (63904470262319465666973097385454091240148962251595820258014625319403147310721292495103226625081411506894546857975176100911169587332493896484375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanP6) / (13 : Rat)) = N3.frac (63904470262319465666973097385454091240148962251595820258014625319403147310721292495103226625081411506894546857975176100911169587332493896484375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((172448069040134170559176278257190498539667232719075109965320046371552808928763352292855787540813075553470785113626107947650591577552935 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (63904470262319465666973097385454091240148962251595820258014625319403147310721292495103226625081411506894546857975176100911169587332493896484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanH0) - ((q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanP6) / (13 : Rat))) = N3.frac (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((172448069040134170559176278257190498539667232719075109965320046371552808928763352292855787540813075553470785113626107947650591577552935 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (63904470262319465666973097385454091240148962251595820258014625319403147310721292495103226625081411506894546857975176100911169587332493896484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2710200001669000970568231333568320608182904093600295843026861574431858132826938713147490236248371391557261381834256362940494132204789356653514646414814512217155 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanH0) + ((q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanP6) / (13 : Rat))) = N3.frac (2710200001669000970568231333568320608182904093600295843026861574431858132826938713147490236248371391557261381834256362940494132204789356653514646414814512217155) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12076772287 : Int) * 1099511627776 - (96614178295 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G027082P00AtanUp - q11EdgeS002G027082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2710200001669000970568231333568320608182904093600295843026861574431858132826938713147490236248371391557261381834256362940494132204789356653514646414814512217155 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanH0) + ((q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P00AtanUp - q11EdgeS002G027082P00AtanDown)) = N3.frac (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G027082P00AtanSeries.lo = N3.frac (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e2b294398440814
  have hBridge52 : q11EdgeS002G027082P00AtanSeries.hi = N3.frac (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_629a91b7e13cd645
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanH0) - ((q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanP6) / (13 : Rat))) = q11EdgeS002G027082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanH0) + ((q11EdgeS002G027082P00AtanDown * q11EdgeS002G027082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P00AtanUp - q11EdgeS002G027082P00AtanDown)) = q11EdgeS002G027082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_566a1f92ebe56612 : q11EdgeS002G027082P00AtanShifted.lo = N3.frac (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcc0d4da4984c127 : q11EdgeS002G027082P00AtanShifted.hi = N3.frac (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P00AtanShifted_exact : atanS q11EdgeS002G027082P00AtanReduced = q11EdgeS002G027082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082P00AtanReduced q11EdgeS002G027082P00AtanRatio q11EdgeS002G027082P00AtanIndex q11EdgeS002G027082P00AtanSeries q11EdgeS002G027082P00AtanShifted
    q11EdgeS002G027082P00AtanIndex_exact q11EdgeS002G027082P00AtanRatio_exact q11EdgeS002G027082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P00AtanSeries.lo = N3.frac (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e2b294398440814
  have hBridge5 : q11EdgeS002G027082P00AtanSeries.hi = N3.frac (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_629a91b7e13cd645
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G027082P00AtanSeries.lo) = N3.frac (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G027082P00AtanSeries.hi) = N3.frac (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G027082P00AtanShifted.lo = N3.frac (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_566a1f92ebe56612
  have hBridge17 : q11EdgeS002G027082P00AtanShifted.hi = N3.frac (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcc0d4da4984c127
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G027082P00AtanSeries.lo) = q11EdgeS002G027082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G027082P00AtanSeries.hi) = q11EdgeS002G027082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G027082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_325857924ddde719 : q11EdgeS002G027082P00AtanPositive.lo = N3.frac (4373809782297827077334274577740129345619236293387811916449866121522539532876639533331768577166622059793970765876065670860827840346274722660139955047164669697538250578509280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1c5dad63ce28565 : q11EdgeS002G027082P00AtanPositive.hi = N3.frac (4373809782300517621886142325437217862947676266777080662431549880587447117010078069977343750023061245812774525595086995674565143320313379020678803063292114312864435666875468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P00AtanPositive_exact : atanP q11EdgeS002G027082P00AtanMagnitude = q11EdgeS002G027082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082P00AtanMagnitude q11EdgeS002G027082P00AtanReduced q11EdgeS002G027082P00AtanShifted q11EdgeS002G027082P00AtanPositive
    q11EdgeS002G027082P00AtanReduced_exact q11EdgeS002G027082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P00AtanMagnitude = N3.frac (1196481646890462751471) (105134941950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (105134941950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105134941949999999999 rfl
  have hInt7 : (1 : Int) * 105134941950000000000 < (1196481646890462751471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1091346704940462751470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082P00AtanShifted.lo = N3.frac (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_566a1f92ebe56612
  have hBridge24 : q11EdgeS002G027082P00AtanShifted.hi = N3.frac (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcc0d4da4984c127
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2710200001697124803258028107580837417626110728848784963694130299529948277876203687142517504720035229239760381002435243762966884470454447466409354577138880412739 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4373809782297827077334274577740129345619236293387811916449866121522539532876639533331768577166622059793970765876065670860827840346274722660139955047164669697538250578509280557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P00AtanShifted.hi) = N3.frac (4373809782297827077334274577740129345619236293387811916449866121522539532876639533331768577166622059793970765876065670860827840346274722660139955047164669697538250578509280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2710200001668912398972447758788906183469927854229836996565180862624980524556246020385317576536973178485159018997907807098548978610713493772466603578273984873405 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4373809782300517621886142325437217862947676266777080662431549880587447117010078069977343750023061245812774525595086995674565143320313379020678803063292114312864435666875468499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P00AtanShifted.lo) = N3.frac (4373809782300517621886142325437217862947676266777080662431549880587447117010078069977343750023061245812774525595086995674565143320313379020678803063292114312864435666875468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082P00AtanPositive.lo = N3.frac (4373809782297827077334274577740129345619236293387811916449866121522539532876639533331768577166622059793970765876065670860827840346274722660139955047164669697538250578509280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_325857924ddde719
  have hBridge46 : q11EdgeS002G027082P00AtanPositive.hi = N3.frac (4373809782300517621886142325437217862947676266777080662431549880587447117010078069977343750023061245812774525595086995674565143320313379020678803063292114312864435666875468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1c5dad63ce28565
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4373809782297827077334274577740129345619236293387811916449866121522539532876639533331768577166622059793970765876065670860827840346274722660139955047164669697538250578509280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4373809782297827077334274577740129345619236293387811916449866121522539532876639533331768577166622059793970765876065670860827840346274722660139955047164669697538250578509280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P00AtanShifted.hi) = q11EdgeS002G027082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4373809782300517621886142325437217862947676266777080662431549880587447117010078069977343750023061245812774525595086995674565143320313379020678803063292114312864435666875468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4373809782300517621886142325437217862947676266777080662431549880587447117010078069977343750023061245812774525595086995674565143320313379020678803063292114312864435666875468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P00AtanShifted.lo) = q11EdgeS002G027082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082P00AtanValue_exact : atanI q11EdgeS002G027082P00AtanArgument = q11EdgeS002G027082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082P00AtanArgument q11EdgeS002G027082P00AtanMagnitude q11EdgeS002G027082P00AtanPositive q11EdgeS002G027082P00AtanValue
    q11EdgeS002G027082P00AtanMagnitude_exact q11EdgeS002G027082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P00AtanArgument = N3.frac (1196481646890462751471) (105134941950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (105134941950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105134941949999999999 rfl
  have hInt7 : (0 : Int) * 105134941950000000000 ≤ (1196481646890462751471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1196481646890462751471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P00AtanPositive.lo = N3.frac (4373809782297827077334274577740129345619236293387811916449866121522539532876639533331768577166622059793970765876065670860827840346274722660139955047164669697538250578509280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_325857924ddde719
  have hBridge10 : q11EdgeS002G027082P00AtanPositive.hi = N3.frac (4373809782300517621886142325437217862947676266777080662431549880587447117010078069977343750023061245812774525595086995674565143320313379020678803063292114312864435666875468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1c5dad63ce28565
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1630742159814 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4373809782297827077334274577740129345619236293387811916449866121522539532876639533331768577166622059793970765876065670860827840346274722660139955047164669697538250578509280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2149048178684890436262119562649213445678517006064265546619264059335232163467719364296377609309060013971853122992291476876902885567657811717418633530723416000112748749737951232 rfl
  have hInt13 : (4373809782297827077334274577740129345619236293387811916449866121522539532876639533331768577166622059793970765876065670860827840346274722660139955047164669697538250578509280557 : Int) * 1099511627776 < ((1630742159814 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 799949419968743774432763035222770630553455813215931522226233134182574773713251942197960416867347041205380690738227391095300940854530338884325036974545422399887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G027082P00AtanPositive.lo) = N3.frac (1630742159814) 1099511627776 := root129_rdn_cert (1630742159814 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1630742159816 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4373809782300517621886142325437217862947676266777080662431549880587447117010078069977343750023061245812774525595086995674565143320313379020678803063292114312864435666875468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2158335599859211957067908028528647329387546771427437488492900335382101045510533152958060565820035751764536544870094607942027982869434375811829891890034501305878453218101428223 rfl
  have hInt17 : (4373809782300517621886142325437217862947676266777080662431549880587447117010078069977343750023061245812774525595086995674565143320313379020678803063292114312864435666875468499 : Int) * 1099511627776 ≤ (1630742159816 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 790661998794422253626974569343336746844426047852759580352596858135705891670438153536277460356371303412697268860424260030175843552753774789913778615234337094121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G027082P00AtanPositive.hi) = N3.frac (1630742159816) 1099511627776 := root129_rup_cert (1630742159816 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082P00AtanValue.lo = N3.frac (815371079907) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G027082P00AtanValue.hi = N3.frac (203842769977) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1630742159814 : Int) * 549755813888 = (815371079907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082P00AtanPositive.lo) = q11EdgeS002G027082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1630742159816 : Int) * 137438953472 = (203842769977 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082P00AtanPositive.hi) = q11EdgeS002G027082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082P00 : EV := ⟨⟨((-15502627007 : Rat) / 68719476736), ((-248042032109 : Rat) / 1099511627776)⟩, ⟨((840259695239 : Rat) / 1099511627776), ((105032461905 : Rat) / 137438953472)⟩, ⟨((815371079907 : Rat) / 549755813888), ((203842769977 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G027082P00AtU_exact : edge q11EdgeS002G027082P00U q11EdgeS002G027082Y = q11EdgeS002G027082P00 := by
  refine q11Edge082_exact q11EdgeS002G027082P00U q11EdgeS002G027082Y q11EdgeS002G027082P00LogArgument q11EdgeS002G027082P00AtanArgument q11EdgeS002G027082P00LogValue q11EdgeS002G027082P00AtanValue q11EdgeS002G027082P00
    q11EdgeS002G027082P00LogArgument_exact q11EdgeS002G027082P00AtanArgument_exact q11EdgeS002G027082P00LogValue_exact q11EdgeS002G027082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P00U = N3.frac (10768334822014164763239) (5034145872028573805000) := rfl
  have hBridge5 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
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
  have hInt17 : 0 < (5034145872028573805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5034145872028573804999 rfl
  have hInt18 : (0 : Int) * 5034145872028573805000 ≤ (10768334822014164763239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10768334822014164763239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082P00LogValue.lo = N3.frac (840259695239) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G027082P00LogValue.hi = N3.frac (105032461905) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (840259695239 : Int) * (1099511627776 : Int) = (840259695239 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P00LogValue.lo) = N3.frac (840259695239) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (105032461905 : Int) * (137438953472 : Int) = (105032461905 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P00LogValue.hi) = N3.frac (105032461905) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082P00AtanValue.lo = N3.frac (815371079907) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G027082P00AtanValue.hi = N3.frac (203842769977) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((840259695239 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-259251932537 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P00LogValue.lo) - (1 : Rat)) = N3.frac (-259251932537) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10768334822014164763239 : Int) * (-259251932537 : Int) * (5535101922215968171519304007680000 : Int) = (-2791711612812644145657639805607343 : Int) * 5034145872028573805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2791711612812644145657639805607343) (5535101922215968171519304007680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4324298376731225133999456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (815371079907 : Int) * (4324298376731225133999456256 : Int) = (1205493625599345793106015625 : Int) * 1006829174405714761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082P00AtanValue.lo) = N3.frac (1205493625599345793106015625) (4324298376731225133999456256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4324298376731225133999456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2791711612812644145657639805607343 : Int) * 4324298376731225133999456256 + (1205493625599345793106015625 : Int) * 5535101922215968171519304007680000) * (5535101922215968171519304007680000 : Int) = (-1248679772045481530481939805607343 : Int) * 5535101922215968171519304007680000 * 4324298376731225133999456256 := rfl
  have hBridge57 : ((q11EdgeS002G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P00AtanValue.lo)) = N3.frac (-1248679772045481530481939805607343) (5535101922215968171519304007680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((105032461905 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-32406491567 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P00LogValue.hi) - (1 : Rat)) = N3.frac (-32406491567) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (691887740276996021439913000960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10768334822014164763239 : Int) * (-32406491567 : Int) * (691887740276996021439913000960000 : Int) = (-348963951600234476354453205105513 : Int) * 5034145872028573805000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P00LogValue.hi) - (1 : Rat))) = N3.frac (-348963951600234476354453205105513) (691887740276996021439913000960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1081074594182806283499864064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (203842769977 : Int) * (1081074594182806283499864064 : Int) = (301373406400206063306796875 : Int) * 1006829174405714761 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082P00AtanValue.hi) = N3.frac (301373406400206063306796875) (1081074594182806283499864064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (691887740276996021439913000960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081074594182806283499864064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (691887740276996021439913000960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-348963951600234476354453205105513 : Int) * 1081074594182806283499864064 + (301373406400206063306796875 : Int) * 691887740276996021439913000960000) * (691887740276996021439913000960000 : Int) = (-156084971504102595838103205105513 : Int) * 691887740276996021439913000960000 * 1081074594182806283499864064 := rfl
  have hBridge77 : ((q11EdgeS002G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P00AtanValue.hi)) = N3.frac (-156084971504102595838103205105513) (691887740276996021439913000960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5535101922215968171519304007680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-248042032112 : Int) * 5535101922215968171519304007680000 ≤ (-1248679772045481530481939805607343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794084713219731067474140391800832 rfl
  have hInt80 : (-1248679772045481530481939805607343 : Int) * 1099511627776 < ((-248042032112 : Int)+1) * 5535101922215968171519304007680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4741017208996237104045163615879167 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P00AtanValue.lo))) = N3.frac (-248042032112) 1099511627776 := root129_rdn_cert (-248042032112 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (691887740276996021439913000960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-248042032109 : Int)-1) * 691887740276996021439913000960000 < (-156084971504102595838103205105513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455567232281251009881388364070911 rfl
  have hInt84 : (-156084971504102595838103205105513 : Int) * 1099511627776 ≤ (-248042032109 : Int) * 691887740276996021439913000960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236320507995745011558524636889088 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P00AtanValue.hi))) = N3.frac (-248042032109) 1099511627776 := root129_rup_cert (-248042032109 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082P00.g.lo = N3.frac (-15502627007) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-248042032112 : Int) * 68719476736 = (-15502627007 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P00AtanValue.lo))) = q11EdgeS002G027082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082P00.g.hi = N3.frac (-248042032109) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-248042032109 : Int) * 1099511627776 = (-248042032109 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P00AtanValue.hi))) = q11EdgeS002G027082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082P00.l.lo = N3.frac (840259695239) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (840259695239 : Int) * 1099511627776 = (840259695239 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P00LogValue.lo) = q11EdgeS002G027082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082P00.l.hi = N3.frac (105032461905) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (105032461905 : Int) * 137438953472 = (105032461905 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P00LogValue.hi) = q11EdgeS002G027082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082P00.a.lo = N3.frac (815371079907) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (815371079907 : Int) * 549755813888 = (815371079907 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G027082P00AtanValue.lo = q11EdgeS002G027082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082P00.a.hi = N3.frac (203842769977) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (203842769977 : Int) * 137438953472 = (203842769977 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G027082P00AtanValue.hi = q11EdgeS002G027082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082P00_exact : edge (q11EdgeS002G027082X - pinnedEdge 0) q11EdgeS002G027082Y = q11EdgeS002G027082P00 := by
  rw [q11EdgeS002G027082P00U_exact]
  exact q11EdgeS002G027082P00AtU_exact

end Li2Lean.P0.Q11Data
end
