/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G039.Coordinates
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
def q11EdgeS003G039082P00U : Rat := ((10659694523907790355991 : Rat) / 5305610884788130045000)
def q11EdgeS003G039082P00LogArgument : Rat := ((121642357547616897146325549205016266509592081 : Rat) / 28149506860782284146139968527831702025000000)
def q11EdgeS003G039082P00AtanArgument : Rat := ((10659694523907790355991 : Rat) / 2830772015650000000000)
theorem q11EdgeS003G039082P00U_exact : q11EdgeS003G039082X - pinnedEdge 0 = q11EdgeS003G039082P00U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 32 - (8 : Int) * 5305610884788130045000) * (5305610884788130045000 : Int) = (10659694523907790355991 : Int) * 5305610884788130045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G039082X - pinnedEdge 0) = N3.frac (10659694523907790355991) (5305610884788130045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082P00U = N3.frac (10659694523907790355991) (5305610884788130045000) := rfl
  have hInt9 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10659694523907790355991 : Int) * 5305610884788130045000 = (10659694523907790355991 : Int) * 5305610884788130045000 := rfl
  have hBridge12 : (q11EdgeS003G039082X - pinnedEdge 0) = q11EdgeS003G039082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082P00LogArgument_exact : q11EdgeS003G039082P00U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082P00LogArgument := by
  have hBridge1 : q11EdgeS003G039082P00U = N3.frac (10659694523907790355991) (5305610884788130045000) := rfl
  have hInt2 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10659694523907790355991 : Int) * (10659694523907790355991 : Int) * (28149506860782284146139968527831702025000000 : Int) = (113629087343029733301403049205016266509592081 : Int) * 5305610884788130045000 * 5305610884788130045000 := rfl
  have hBridge6 : (q11EdgeS003G039082P00U * q11EdgeS003G039082P00U) = N3.frac (113629087343029733301403049205016266509592081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00U ^ 2) = (q11EdgeS003G039082P00U * q11EdgeS003G039082P00U) := pow_two q11EdgeS003G039082P00U
  have hBridge8 : (q11EdgeS003G039082P00U ^ 2) = N3.frac (113629087343029733301403049205016266509592081) (28149506860782284146139968527831702025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt10 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1125980274431291365845598741113268081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (566154403130000000 : Int) * (566154403130000000 : Int) * (1125980274431291365845598741113268081 : Int) = (320530808183486553796900000000000000 : Int) * 1061122176957626009 * 1061122176957626009 := rfl
  have hBridge14 : (q11EdgeS003G039082Y * q11EdgeS003G039082Y) = N3.frac (320530808183486553796900000000000000) (1125980274431291365845598741113268081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G039082Y ^ 2) = (q11EdgeS003G039082Y * q11EdgeS003G039082Y) := pow_two q11EdgeS003G039082Y
  have hBridge16 : (q11EdgeS003G039082Y ^ 2) = N3.frac (320530808183486553796900000000000000) (1125980274431291365845598741113268081) := hBridge15.trans hBridge14
  have hInt17 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1125980274431291365845598741113268081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((113629087343029733301403049205016266509592081 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 28149506860782284146139968527831702025000000) * (28149506860782284146139968527831702025000000 : Int) = (121642357547616897146325549205016266509592081 : Int) * 28149506860782284146139968527831702025000000 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082P00U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (121642357547616897146325549205016266509592081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082P00LogArgument = N3.frac (121642357547616897146325549205016266509592081) (28149506860782284146139968527831702025000000) := rfl
  have hInt23 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121642357547616897146325549205016266509592081 : Int) * 28149506860782284146139968527831702025000000 = (121642357547616897146325549205016266509592081 : Int) * 28149506860782284146139968527831702025000000 := rfl
  have hBridge26 : ((q11EdgeS003G039082P00U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082P00AtanArgument_exact : q11EdgeS003G039082P00U / q11EdgeS003G039082Y = q11EdgeS003G039082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G039082P00U = N3.frac (10659694523907790355991) (5305610884788130045000) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10659694523907790355991 : Int) * 1061122176957626009 * (2830772015650000000000 : Int) = (10659694523907790355991 : Int) * 5305610884788130045000 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082P00U / q11EdgeS003G039082Y) = N3.frac (10659694523907790355991) (2830772015650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082P00AtanArgument = N3.frac (10659694523907790355991) (2830772015650000000000) := rfl
  have hInt10 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10659694523907790355991 : Int) * 2830772015650000000000 = (10659694523907790355991 : Int) * 2830772015650000000000 := rfl
  have hBridge13 : (q11EdgeS003G039082P00U / q11EdgeS003G039082Y) = q11EdgeS003G039082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082P00LogK : Int := 2
def q11EdgeS003G039082P00LogDown : Rat := ((1187828859801 : Rat) / 1099511627776)
def q11EdgeS003G039082P00LogUp : Rat := ((593914429901 : Rat) / 549755813888)
def q11EdgeS003G039082P00LogY : Rat := ((88317232025 : Rat) / 2287340487577)
theorem q11EdgeS003G039082P00LogK_exact : logRed q11EdgeS003G039082P00LogArgument = q11EdgeS003G039082P00LogK := by
  have hBridge1 : q11EdgeS003G039082P00LogArgument = N3.frac (121642357547616897146325549205016266509592081) (28149506860782284146139968527831702025000000) := rfl
  have hInt2 : (28149506860782284146139968527831702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3938737254377837640217533587841634816382321 : Int) * 121642357547616897146325549205016266509592081 + (-17020450402655223798341487503810910617107114 : Int) * 28149506860782284146139968527831702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082P00LogArgument.num = (121642357547616897146325549205016266509592081 : Int) ∧ q11EdgeS003G039082P00LogArgument.den = (28149506860782284146139968527831702025000000 : Nat) := N3.canonical hInt2 (3938737254377837640217533587841634816382321) (-17020450402655223798341487503810910617107114) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 121642357547616897146325549205016266509592081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (121642357547616897146325549205016266509592081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 121642357547616897146325549205016266509592081 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28149506860782284146139968527831702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28149506860782284146139968527831702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28149506860782284146139968527831702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (112598027443129136584559874111326808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121642357547616897146325549205016266509592081 : Int) * 1 * (112598027443129136584559874111326808100000000 : Int) = (121642357547616897146325549205016266509592081 : Int) * 28149506860782284146139968527831702025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082P00LogArgument / pow2z (2 : Int)) = N3.frac (121642357547616897146325549205016266509592081) (112598027443129136584559874111326808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (112598027443129136584559874111326808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112598027443129136584559874111326808099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (121642357547616897146325549205016266509592081 : Int) * 3 ≤ (4 : Int) * 112598027443129136584559874111326808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85465037129665854899262848830258432871223757 rfl
  have hBridge42 : (q11EdgeS003G039082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (112598027443129136584559874111326808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112598027443129136584559874111326808099999999 rfl
  have hInt45 : (2 : Int) * 112598027443129136584559874111326808100000000 ≤ (121642357547616897146325549205016266509592081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139731017756592418269856899392395183328776243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G039082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G039082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 121642357547616897146325549205016266509592081 : Int) - (Nat.log2 28149506860782284146139968527831702025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G039082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G039082P00LogDown_exact : rdn (q11EdgeS003G039082P00LogArgument / pow2z q11EdgeS003G039082P00LogK) = q11EdgeS003G039082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G039082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P00LogArgument = N3.frac (121642357547616897146325549205016266509592081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (112598027443129136584559874111326808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121642357547616897146325549205016266509592081 : Int) * 1 * (112598027443129136584559874111326808100000000 : Int) = (121642357547616897146325549205016266509592081 : Int) * 28149506860782284146139968527831702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P00LogArgument / pow2z q11EdgeS003G039082P00LogK) = N3.frac (121642357547616897146325549205016266509592081) (112598027443129136584559874111326808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (112598027443129136584559874111326808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1187828859801 : Int) * 112598027443129136584559874111326808100000000 ≤ (121642357547616897146325549205016266509592081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76664330159423176551197329812091709969241856 rfl
  have hInt18 : (121642357547616897146325549205016266509592081 : Int) * 1099511627776 < ((1187828859801 : Int)+1) * 112598027443129136584559874111326808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35933697283705960033362544299235098130758143 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082P00LogArgument / pow2z q11EdgeS003G039082P00LogK)) = N3.frac (1187828859801) 1099511627776 := root129_rdn_cert (1187828859801 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P00LogDown = N3.frac (1187828859801) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1187828859801 : Int) * 1099511627776 = (1187828859801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082P00LogArgument / pow2z q11EdgeS003G039082P00LogK)) = q11EdgeS003G039082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P00LogUp_exact : rup (q11EdgeS003G039082P00LogArgument / pow2z q11EdgeS003G039082P00LogK) = q11EdgeS003G039082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G039082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P00LogArgument = N3.frac (121642357547616897146325549205016266509592081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (112598027443129136584559874111326808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121642357547616897146325549205016266509592081 : Int) * 1 * (112598027443129136584559874111326808100000000 : Int) = (121642357547616897146325549205016266509592081 : Int) * 28149506860782284146139968527831702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P00LogArgument / pow2z q11EdgeS003G039082P00LogK) = N3.frac (121642357547616897146325549205016266509592081) (112598027443129136584559874111326808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (112598027443129136584559874111326808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1187828859802 : Int)-1) * 112598027443129136584559874111326808100000000 < (121642357547616897146325549205016266509592081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76664330159423176551197329812091709969241855 rfl
  have hInt18 : (121642357547616897146325549205016266509592081 : Int) * 1099511627776 ≤ (1187828859802 : Int) * 112598027443129136584559874111326808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35933697283705960033362544299235098130758144 rfl
  have hBridge19 : (rup (q11EdgeS003G039082P00LogArgument / pow2z q11EdgeS003G039082P00LogK)) = N3.frac (1187828859802) 1099511627776 := root129_rup_cert (1187828859802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P00LogUp = N3.frac (593914429901) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1187828859802 : Int) * 549755813888 = (593914429901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082P00LogArgument / pow2z q11EdgeS003G039082P00LogK)) = q11EdgeS003G039082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P00LogY_exact : logCoordinate q11EdgeS003G039082P00LogDown = q11EdgeS003G039082P00LogY := by
  have hBridge1 : q11EdgeS003G039082P00LogDown = N3.frac (1187828859801) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1187828859801 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (88317232025 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082P00LogDown - (1 : Rat)) = N3.frac (88317232025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1187828859801 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2287340487577 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082P00LogDown + (1 : Rat)) = N3.frac (2287340487577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88317232025 : Int) * 1099511627776 * (2287340487577 : Int) = (88317232025 : Int) * 1099511627776 * (2287340487577 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082P00LogDown - (1 : Rat)) / (q11EdgeS003G039082P00LogDown + (1 : Rat))) = N3.frac (88317232025) (2287340487577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082P00LogDown = ((q11EdgeS003G039082P00LogDown - (1 : Rat)) / (q11EdgeS003G039082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082P00LogDown = N3.frac (88317232025) (2287340487577) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hInt23 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88317232025 : Int) * 2287340487577 = (88317232025 : Int) * 2287340487577 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082P00LogDown = q11EdgeS003G039082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082P00LogH0 : Rat := ((247095412799201035306976280610742070914791823293384204829640578663775394657989504459811003271331096948143152667013059531929012 : Rat) / 246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887)
def q11EdgeS003G039082P00LogH1 : Rat := ((15749056839742416649417397086146423474331315314368762975962489945155486248565307218052586182076445301 : Rat) / 47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903)
def q11EdgeS003G039082P00LogH2 : Rat := ((9032089159663291783129309541506246230656939654987009694229538659929900211232 : Rat) / 45112350725273890412055300703508282481630207813029528478938747744817186853035)
def q11EdgeS003G039082P00LogH3 : Rat := ((246643503880027787632942050076780402563250268969869 : Rat) / 1724502462815525614436700507295986736025683296191583)
def q11EdgeS003G039082P00LogH4 : Rat := ((5238308269859262561367804 : Rat) / 47087338554980892821978361)
def q11EdgeS003G039082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P00LogP1 : Rat := ((7799933472557685600625 : Rat) / 5231926506108988091330929)
def q11EdgeS003G039082P00LogP2 : Rat := ((60838962176325795950645736469144467000390625 : Rat) / 27373054965325803403757150909460106921042592003041)
def q11EdgeS003G039082P00LogP3 : Rat := ((474539857514794554975189648570188083759336571871508337812744140625 : Rat) / 143213811826266318768429526042883436449619707342950884060123008713705355089)
def q11EdgeS003G039082P00LogP4 : Rat := ((3701379318692400830012965990645345196986136933414854991268396898330608114843902587890625 : Rat) / 749284138134747620182763306570802235544298144965556804890413566201474541820296648372245044553247681)
def q11EdgeS003G039082P00LogP5 : Rat := ((28870512442501618454544640470941296347997350454459635423930595741172686211912168096743728605346775054931640625 : Rat) / 3920199542914214521734466202411290520915729972082601518315901500043852778300196026149292168735125664946179678951328672825649)
def q11EdgeS003G039082P00LogP6 : Rat := ((225188076370161518269623702592858172813727473690003143420137102017686744500676561613816836449706678312190752215728819370269775390625 : Rat) / 20510195897809218506251267350182167567813446349896369847437697177090868390439116112306347556629431464882042864718962909401187408692909306715578197921)
theorem q11EdgeS003G039082P00LogH6_exact : hsum (q11EdgeS003G039082P00LogY ^ 2) 6 0 = q11EdgeS003G039082P00LogH6 := by
  have hBridge1 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hInt2 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88317232025 : Int) * (88317232025 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 2287340487577 * 2287340487577 := rfl
  have hBridge6 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00LogY ^ 2) = (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) := pow_two q11EdgeS003G039082P00LogY
  have hBridge8 : (q11EdgeS003G039082P00LogY ^ 2) = N3.frac (7799933472557685600625) (5231926506108988091330929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082P00LogH5_exact : hsum (q11EdgeS003G039082P00LogY ^ 2) 5 1 = q11EdgeS003G039082P00LogH5 := by
  have hBridge1 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hInt2 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88317232025 : Int) * (88317232025 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 2287340487577 * 2287340487577 := rfl
  have hBridge6 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00LogY ^ 2) = (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) := pow_two q11EdgeS003G039082P00LogY
  have hBridge8 : (q11EdgeS003G039082P00LogY ^ 2) = N3.frac (7799933472557685600625) (5231926506108988091330929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7799933472557685600625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5231926506108988091330929 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH6)) = q11EdgeS003G039082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P00LogY ^ 2) 5 0 q11EdgeS003G039082P00LogH6 q11EdgeS003G039082P00LogH5 q11EdgeS003G039082P00LogH6_exact hBridge32
theorem q11EdgeS003G039082P00LogH4_exact : hsum (q11EdgeS003G039082P00LogY ^ 2) 4 2 = q11EdgeS003G039082P00LogH4 := by
  have hBridge1 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hInt2 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88317232025 : Int) * (88317232025 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 2287340487577 * 2287340487577 := rfl
  have hBridge6 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00LogY ^ 2) = (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) := pow_two q11EdgeS003G039082P00LogY
  have hBridge8 : (q11EdgeS003G039082P00LogY ^ 2) = N3.frac (7799933472557685600625) (5231926506108988091330929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P00LogH4 = N3.frac (5238308269859262561367804) (47087338554980892821978361) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7799933472557685600625 : Int) * (1 : Int) * (5231926506108988091330929 : Int) = (709084861141607781875 : Int) * 5231926506108988091330929 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH5) = N3.frac (709084861141607781875) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47087338554980892821978361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5231926506108988091330929 + (709084861141607781875 : Int) * 9) * (47087338554980892821978361 : Int) = (5238308269859262561367804 : Int) * 9 * 5231926506108988091330929 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH5)) = N3.frac (5238308269859262561367804) (47087338554980892821978361) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47087338554980892821978361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47087338554980892821978361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5238308269859262561367804 : Int) * 47087338554980892821978361 = (5238308269859262561367804 : Int) * 47087338554980892821978361 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH5)) = q11EdgeS003G039082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P00LogY ^ 2) 4 1 q11EdgeS003G039082P00LogH5 q11EdgeS003G039082P00LogH4 q11EdgeS003G039082P00LogH5_exact hBridge32
theorem q11EdgeS003G039082P00LogH3_exact : hsum (q11EdgeS003G039082P00LogY ^ 2) 3 3 = q11EdgeS003G039082P00LogH3 := by
  have hBridge1 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hInt2 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88317232025 : Int) * (88317232025 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 2287340487577 * 2287340487577 := rfl
  have hBridge6 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00LogY ^ 2) = (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) := pow_two q11EdgeS003G039082P00LogY
  have hBridge8 : (q11EdgeS003G039082P00LogY ^ 2) = N3.frac (7799933472557685600625) (5231926506108988091330929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P00LogH3 = N3.frac (246643503880027787632942050076780402563250268969869) (1724502462815525614436700507295986736025683296191583) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P00LogH4 = N3.frac (5238308269859262561367804) (47087338554980892821978361) := rfl
  have hInt19 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47087338554980892821978361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (246357494687932230633814358185140962289383328027369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7799933472557685600625 : Int) * (5238308269859262561367804 : Int) * (246357494687932230633814358185140962289383328027369 : Int) = (40858456013650999875384555948491467695277277500 : Int) * 5231926506108988091330929 * 47087338554980892821978361 := rfl
  have hBridge23 : ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH4) = N3.frac (40858456013650999875384555948491467695277277500) (246357494687932230633814358185140962289383328027369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (246357494687932230633814358185140962289383328027369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1724502462815525614436700507295986736025683296191583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 246357494687932230633814358185140962289383328027369 + (40858456013650999875384555948491467695277277500 : Int) * 7) * (1724502462815525614436700507295986736025683296191583 : Int) = (246643503880027787632942050076780402563250268969869 : Int) * 7 * 246357494687932230633814358185140962289383328027369 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH4)) = N3.frac (246643503880027787632942050076780402563250268969869) (1724502462815525614436700507295986736025683296191583) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1724502462815525614436700507295986736025683296191583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1724502462815525614436700507295986736025683296191583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (246643503880027787632942050076780402563250268969869 : Int) * 1724502462815525614436700507295986736025683296191583 = (246643503880027787632942050076780402563250268969869 : Int) * 1724502462815525614436700507295986736025683296191583 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH4)) = q11EdgeS003G039082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P00LogY ^ 2) 3 2 q11EdgeS003G039082P00LogH4 q11EdgeS003G039082P00LogH3 q11EdgeS003G039082P00LogH4_exact hBridge32
theorem q11EdgeS003G039082P00LogH2_exact : hsum (q11EdgeS003G039082P00LogY ^ 2) 2 4 = q11EdgeS003G039082P00LogH2 := by
  have hBridge1 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hInt2 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88317232025 : Int) * (88317232025 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 2287340487577 * 2287340487577 := rfl
  have hBridge6 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00LogY ^ 2) = (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) := pow_two q11EdgeS003G039082P00LogY
  have hBridge8 : (q11EdgeS003G039082P00LogY ^ 2) = N3.frac (7799933472557685600625) (5231926506108988091330929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P00LogH2 = N3.frac (9032089159663291783129309541506246230656939654987009694229538659929900211232) (45112350725273890412055300703508282481630207813029528478938747744817186853035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P00LogH3 = N3.frac (246643503880027787632942050076780402563250268969869) (1724502462815525614436700507295986736025683296191583) := rfl
  have hInt19 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1724502462815525614436700507295986736025683296191583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9022470145054778082411060140701656496326041562605905695787749548963437370607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7799933472557685600625 : Int) * (246643503880027787632942050076780402563250268969869 : Int) * (9022470145054778082411060140701656496326041562605905695787749548963437370607 : Int) = (1923802921702740143649880160917946866179618476220799688357822193292568125 : Int) * 5231926506108988091330929 * 1724502462815525614436700507295986736025683296191583 := rfl
  have hBridge23 : ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH3) = N3.frac (1923802921702740143649880160917946866179618476220799688357822193292568125) (9022470145054778082411060140701656496326041562605905695787749548963437370607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9022470145054778082411060140701656496326041562605905695787749548963437370607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45112350725273890412055300703508282481630207813029528478938747744817186853035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9022470145054778082411060140701656496326041562605905695787749548963437370607 + (1923802921702740143649880160917946866179618476220799688357822193292568125 : Int) * 5) * (45112350725273890412055300703508282481630207813029528478938747744817186853035 : Int) = (9032089159663291783129309541506246230656939654987009694229538659929900211232 : Int) * 5 * 9022470145054778082411060140701656496326041562605905695787749548963437370607 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH3)) = N3.frac (9032089159663291783129309541506246230656939654987009694229538659929900211232) (45112350725273890412055300703508282481630207813029528478938747744817186853035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45112350725273890412055300703508282481630207813029528478938747744817186853035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45112350725273890412055300703508282481630207813029528478938747744817186853035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9032089159663291783129309541506246230656939654987009694229538659929900211232 : Int) * 45112350725273890412055300703508282481630207813029528478938747744817186853035 = (9032089159663291783129309541506246230656939654987009694229538659929900211232 : Int) * 45112350725273890412055300703508282481630207813029528478938747744817186853035 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH3)) = q11EdgeS003G039082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P00LogY ^ 2) 2 3 q11EdgeS003G039082P00LogH3 q11EdgeS003G039082P00LogH2 q11EdgeS003G039082P00LogH3_exact hBridge32
theorem q11EdgeS003G039082P00LogH1_exact : hsum (q11EdgeS003G039082P00LogY ^ 2) 1 5 = q11EdgeS003G039082P00LogH1 := by
  have hBridge1 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hInt2 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88317232025 : Int) * (88317232025 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 2287340487577 * 2287340487577 := rfl
  have hBridge6 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00LogY ^ 2) = (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) := pow_two q11EdgeS003G039082P00LogY
  have hBridge8 : (q11EdgeS003G039082P00LogY ^ 2) = N3.frac (7799933472557685600625) (5231926506108988091330929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P00LogH1 = N3.frac (15749056839742416649417397086146423474331315314368762975962489945155486248565307218052586182076445301) (47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P00LogH2 = N3.frac (9032089159663291783129309541506246230656939654987009694229538659929900211232) (45112350725273890412055300703508282481630207813029528478938747744817186853035) := rfl
  have hInt19 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45112350725273890412055300703508282481630207813029528478938747744817186853035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7799933472557685600625 : Int) * (9032089159663291783129309541506246230656939654987009694229538659929900211232 : Int) * (47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903 : Int) = (14089938912716625579367648159576527901054270092070073263805054924520870339077602235440246458244000 : Int) * 5231926506108988091330929 * 45112350725273890412055300703508282481630207813029528478938747744817186853035 := rfl
  have hBridge23 : ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH2) = N3.frac (14089938912716625579367648159576527901054270092070073263805054924520870339077602235440246458244000) (47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903 + (14089938912716625579367648159576527901054270092070073263805054924520870339077602235440246458244000 : Int) * 3) * (47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903 : Int) = (15749056839742416649417397086146423474331315314368762975962489945155486248565307218052586182076445301 : Int) * 3 * 47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH2)) = N3.frac (15749056839742416649417397086146423474331315314368762975962489945155486248565307218052586182076445301) (47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15749056839742416649417397086146423474331315314368762975962489945155486248565307218052586182076445301 : Int) * 47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903 = (15749056839742416649417397086146423474331315314368762975962489945155486248565307218052586182076445301 : Int) * 47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH2)) = q11EdgeS003G039082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P00LogY ^ 2) 1 4 q11EdgeS003G039082P00LogH2 q11EdgeS003G039082P00LogH1 q11EdgeS003G039082P00LogH2_exact hBridge32
theorem q11EdgeS003G039082P00LogH0_exact : hsum (q11EdgeS003G039082P00LogY ^ 2) 0 6 = q11EdgeS003G039082P00LogH0 := by
  have hBridge1 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hInt2 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88317232025 : Int) * (88317232025 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 2287340487577 * 2287340487577 := rfl
  have hBridge6 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00LogY ^ 2) = (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) := pow_two q11EdgeS003G039082P00LogY
  have hBridge8 : (q11EdgeS003G039082P00LogY ^ 2) = N3.frac (7799933472557685600625) (5231926506108988091330929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P00LogH0 = N3.frac (247095412799201035306976280610742070914791823293384204829640578663775394657989504459811003271331096948143152667013059531929012) (246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P00LogH1 = N3.frac (15749056839742416649417397086146423474331315314368762975962489945155486248565307218052586182076445301) (47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903) := rfl
  have hInt19 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7799933472557685600625 : Int) * (15749056839742416649417397086146423474331315314368762975962489945155486248565307218052586182076445301 : Int) * (246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887 : Int) = (122841595605520437704909858830768097100835052180309175738784161012669625077154812405596641018180056533832893079353143913125 : Int) * 5231926506108988091330929 * 47204900702489100071514088313960540839290783132830078708096054670692896134678688847451437806854603903 := rfl
  have hBridge23 : ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH1) = N3.frac (122841595605520437704909858830768097100835052180309175738784161012669625077154812405596641018180056533832893079353143913125) (246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887 + (122841595605520437704909858830768097100835052180309175738784161012669625077154812405596641018180056533832893079353143913125 : Int) * 1) * (246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887 : Int) = (247095412799201035306976280610742070914791823293384204829640578663775394657989504459811003271331096948143152667013059531929012 : Int) * 1 * 246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH1)) = N3.frac (247095412799201035306976280610742070914791823293384204829640578663775394657989504459811003271331096948143152667013059531929012) (246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247095412799201035306976280610742070914791823293384204829640578663775394657989504459811003271331096948143152667013059531929012 : Int) * 246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887 = (247095412799201035306976280610742070914791823293384204829640578663775394657989504459811003271331096948143152667013059531929012 : Int) * 246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P00LogY ^ 2) * q11EdgeS003G039082P00LogH1)) = q11EdgeS003G039082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P00LogY ^ 2) 0 5 q11EdgeS003G039082P00LogH1 q11EdgeS003G039082P00LogH0 q11EdgeS003G039082P00LogH1_exact hBridge32
theorem q11EdgeS003G039082P00LogP0_exact : (q11EdgeS003G039082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P00LogP0 := by
  have hBridge1 : q11EdgeS003G039082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082P00LogP1_exact : (q11EdgeS003G039082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P00LogP1 := by
  have hBridge1 : q11EdgeS003G039082P00LogP1 = N3.frac (7799933472557685600625) (5231926506108988091330929) := rfl
  have hBridge2 : q11EdgeS003G039082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hInt4 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88317232025 : Int) * (88317232025 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 2287340487577 * 2287340487577 := rfl
  have hBridge8 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P00LogY ^ 2) = (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) := pow_two q11EdgeS003G039082P00LogY
  have hBridge10 : (q11EdgeS003G039082P00LogY ^ 2) = N3.frac (7799933472557685600625) (5231926506108988091330929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7799933472557685600625 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 1 * 5231926506108988091330929 := rfl
  have hBridge15 : (q11EdgeS003G039082P00LogP0 * (q11EdgeS003G039082P00LogY ^ 2)) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7799933472557685600625 : Int) * 5231926506108988091330929 = (7799933472557685600625 : Int) * 5231926506108988091330929 := rfl
  have hBridge19 : (q11EdgeS003G039082P00LogP0 * (q11EdgeS003G039082P00LogY ^ 2)) = q11EdgeS003G039082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P00LogY ^ 2) 0 q11EdgeS003G039082P00LogP0 q11EdgeS003G039082P00LogP1 q11EdgeS003G039082P00LogP0_exact hBridge19
theorem q11EdgeS003G039082P00LogP2_exact : (q11EdgeS003G039082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P00LogP2 := by
  have hBridge1 : q11EdgeS003G039082P00LogP2 = N3.frac (60838962176325795950645736469144467000390625) (27373054965325803403757150909460106921042592003041) := rfl
  have hBridge2 : q11EdgeS003G039082P00LogP1 = N3.frac (7799933472557685600625) (5231926506108988091330929) := rfl
  have hBridge3 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hInt4 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88317232025 : Int) * (88317232025 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 2287340487577 * 2287340487577 := rfl
  have hBridge8 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P00LogY ^ 2) = (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) := pow_two q11EdgeS003G039082P00LogY
  have hBridge10 : (q11EdgeS003G039082P00LogY ^ 2) = N3.frac (7799933472557685600625) (5231926506108988091330929) := hBridge9.trans hBridge8
  have hInt11 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27373054965325803403757150909460106921042592003041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7799933472557685600625 : Int) * (7799933472557685600625 : Int) * (27373054965325803403757150909460106921042592003041 : Int) = (60838962176325795950645736469144467000390625 : Int) * 5231926506108988091330929 * 5231926506108988091330929 := rfl
  have hBridge15 : (q11EdgeS003G039082P00LogP1 * (q11EdgeS003G039082P00LogY ^ 2)) = N3.frac (60838962176325795950645736469144467000390625) (27373054965325803403757150909460106921042592003041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27373054965325803403757150909460106921042592003041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27373054965325803403757150909460106921042592003041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60838962176325795950645736469144467000390625 : Int) * 27373054965325803403757150909460106921042592003041 = (60838962176325795950645736469144467000390625 : Int) * 27373054965325803403757150909460106921042592003041 := rfl
  have hBridge19 : (q11EdgeS003G039082P00LogP1 * (q11EdgeS003G039082P00LogY ^ 2)) = q11EdgeS003G039082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P00LogY ^ 2) 1 q11EdgeS003G039082P00LogP1 q11EdgeS003G039082P00LogP2 q11EdgeS003G039082P00LogP1_exact hBridge19
theorem q11EdgeS003G039082P00LogP3_exact : (q11EdgeS003G039082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P00LogP3 := by
  have hBridge1 : q11EdgeS003G039082P00LogP3 = N3.frac (474539857514794554975189648570188083759336571871508337812744140625) (143213811826266318768429526042883436449619707342950884060123008713705355089) := rfl
  have hBridge2 : q11EdgeS003G039082P00LogP2 = N3.frac (60838962176325795950645736469144467000390625) (27373054965325803403757150909460106921042592003041) := rfl
  have hBridge3 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hInt4 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88317232025 : Int) * (88317232025 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 2287340487577 * 2287340487577 := rfl
  have hBridge8 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P00LogY ^ 2) = (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) := pow_two q11EdgeS003G039082P00LogY
  have hBridge10 : (q11EdgeS003G039082P00LogY ^ 2) = N3.frac (7799933472557685600625) (5231926506108988091330929) := hBridge9.trans hBridge8
  have hInt11 : (27373054965325803403757150909460106921042592003041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143213811826266318768429526042883436449619707342950884060123008713705355089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60838962176325795950645736469144467000390625 : Int) * (7799933472557685600625 : Int) * (143213811826266318768429526042883436449619707342950884060123008713705355089 : Int) = (474539857514794554975189648570188083759336571871508337812744140625 : Int) * 27373054965325803403757150909460106921042592003041 * 5231926506108988091330929 := rfl
  have hBridge15 : (q11EdgeS003G039082P00LogP2 * (q11EdgeS003G039082P00LogY ^ 2)) = N3.frac (474539857514794554975189648570188083759336571871508337812744140625) (143213811826266318768429526042883436449619707342950884060123008713705355089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (143213811826266318768429526042883436449619707342950884060123008713705355089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143213811826266318768429526042883436449619707342950884060123008713705355089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (474539857514794554975189648570188083759336571871508337812744140625 : Int) * 143213811826266318768429526042883436449619707342950884060123008713705355089 = (474539857514794554975189648570188083759336571871508337812744140625 : Int) * 143213811826266318768429526042883436449619707342950884060123008713705355089 := rfl
  have hBridge19 : (q11EdgeS003G039082P00LogP2 * (q11EdgeS003G039082P00LogY ^ 2)) = q11EdgeS003G039082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P00LogY ^ 2) 2 q11EdgeS003G039082P00LogP2 q11EdgeS003G039082P00LogP3 q11EdgeS003G039082P00LogP2_exact hBridge19
theorem q11EdgeS003G039082P00LogP4_exact : (q11EdgeS003G039082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P00LogP4 := by
  have hBridge1 : q11EdgeS003G039082P00LogP4 = N3.frac (3701379318692400830012965990645345196986136933414854991268396898330608114843902587890625) (749284138134747620182763306570802235544298144965556804890413566201474541820296648372245044553247681) := rfl
  have hBridge2 : q11EdgeS003G039082P00LogP3 = N3.frac (474539857514794554975189648570188083759336571871508337812744140625) (143213811826266318768429526042883436449619707342950884060123008713705355089) := rfl
  have hBridge3 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hInt4 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88317232025 : Int) * (88317232025 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 2287340487577 * 2287340487577 := rfl
  have hBridge8 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P00LogY ^ 2) = (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) := pow_two q11EdgeS003G039082P00LogY
  have hBridge10 : (q11EdgeS003G039082P00LogY ^ 2) = N3.frac (7799933472557685600625) (5231926506108988091330929) := hBridge9.trans hBridge8
  have hInt11 : (143213811826266318768429526042883436449619707342950884060123008713705355089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (749284138134747620182763306570802235544298144965556804890413566201474541820296648372245044553247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (474539857514794554975189648570188083759336571871508337812744140625 : Int) * (7799933472557685600625 : Int) * (749284138134747620182763306570802235544298144965556804890413566201474541820296648372245044553247681 : Int) = (3701379318692400830012965990645345196986136933414854991268396898330608114843902587890625 : Int) * 143213811826266318768429526042883436449619707342950884060123008713705355089 * 5231926506108988091330929 := rfl
  have hBridge15 : (q11EdgeS003G039082P00LogP3 * (q11EdgeS003G039082P00LogY ^ 2)) = N3.frac (3701379318692400830012965990645345196986136933414854991268396898330608114843902587890625) (749284138134747620182763306570802235544298144965556804890413566201474541820296648372245044553247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (749284138134747620182763306570802235544298144965556804890413566201474541820296648372245044553247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (749284138134747620182763306570802235544298144965556804890413566201474541820296648372245044553247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3701379318692400830012965990645345196986136933414854991268396898330608114843902587890625 : Int) * 749284138134747620182763306570802235544298144965556804890413566201474541820296648372245044553247681 = (3701379318692400830012965990645345196986136933414854991268396898330608114843902587890625 : Int) * 749284138134747620182763306570802235544298144965556804890413566201474541820296648372245044553247681 := rfl
  have hBridge19 : (q11EdgeS003G039082P00LogP3 * (q11EdgeS003G039082P00LogY ^ 2)) = q11EdgeS003G039082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P00LogY ^ 2) 3 q11EdgeS003G039082P00LogP3 q11EdgeS003G039082P00LogP4 q11EdgeS003G039082P00LogP3_exact hBridge19
theorem q11EdgeS003G039082P00LogP5_exact : (q11EdgeS003G039082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P00LogP5 := by
  have hBridge1 : q11EdgeS003G039082P00LogP5 = N3.frac (28870512442501618454544640470941296347997350454459635423930595741172686211912168096743728605346775054931640625) (3920199542914214521734466202411290520915729972082601518315901500043852778300196026149292168735125664946179678951328672825649) := rfl
  have hBridge2 : q11EdgeS003G039082P00LogP4 = N3.frac (3701379318692400830012965990645345196986136933414854991268396898330608114843902587890625) (749284138134747620182763306570802235544298144965556804890413566201474541820296648372245044553247681) := rfl
  have hBridge3 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hInt4 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88317232025 : Int) * (88317232025 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 2287340487577 * 2287340487577 := rfl
  have hBridge8 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P00LogY ^ 2) = (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) := pow_two q11EdgeS003G039082P00LogY
  have hBridge10 : (q11EdgeS003G039082P00LogY ^ 2) = N3.frac (7799933472557685600625) (5231926506108988091330929) := hBridge9.trans hBridge8
  have hInt11 : (749284138134747620182763306570802235544298144965556804890413566201474541820296648372245044553247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3920199542914214521734466202411290520915729972082601518315901500043852778300196026149292168735125664946179678951328672825649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3701379318692400830012965990645345196986136933414854991268396898330608114843902587890625 : Int) * (7799933472557685600625 : Int) * (3920199542914214521734466202411290520915729972082601518315901500043852778300196026149292168735125664946179678951328672825649 : Int) = (28870512442501618454544640470941296347997350454459635423930595741172686211912168096743728605346775054931640625 : Int) * 749284138134747620182763306570802235544298144965556804890413566201474541820296648372245044553247681 * 5231926506108988091330929 := rfl
  have hBridge15 : (q11EdgeS003G039082P00LogP4 * (q11EdgeS003G039082P00LogY ^ 2)) = N3.frac (28870512442501618454544640470941296347997350454459635423930595741172686211912168096743728605346775054931640625) (3920199542914214521734466202411290520915729972082601518315901500043852778300196026149292168735125664946179678951328672825649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3920199542914214521734466202411290520915729972082601518315901500043852778300196026149292168735125664946179678951328672825649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3920199542914214521734466202411290520915729972082601518315901500043852778300196026149292168735125664946179678951328672825649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28870512442501618454544640470941296347997350454459635423930595741172686211912168096743728605346775054931640625 : Int) * 3920199542914214521734466202411290520915729972082601518315901500043852778300196026149292168735125664946179678951328672825649 = (28870512442501618454544640470941296347997350454459635423930595741172686211912168096743728605346775054931640625 : Int) * 3920199542914214521734466202411290520915729972082601518315901500043852778300196026149292168735125664946179678951328672825649 := rfl
  have hBridge19 : (q11EdgeS003G039082P00LogP4 * (q11EdgeS003G039082P00LogY ^ 2)) = q11EdgeS003G039082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P00LogY ^ 2) 4 q11EdgeS003G039082P00LogP4 q11EdgeS003G039082P00LogP5 q11EdgeS003G039082P00LogP4_exact hBridge19
theorem q11EdgeS003G039082P00LogP6_exact : (q11EdgeS003G039082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P00LogP6 := by
  have hBridge1 : q11EdgeS003G039082P00LogP6 = N3.frac (225188076370161518269623702592858172813727473690003143420137102017686744500676561613816836449706678312190752215728819370269775390625) (20510195897809218506251267350182167567813446349896369847437697177090868390439116112306347556629431464882042864718962909401187408692909306715578197921) := rfl
  have hBridge2 : q11EdgeS003G039082P00LogP5 = N3.frac (28870512442501618454544640470941296347997350454459635423930595741172686211912168096743728605346775054931640625) (3920199542914214521734466202411290520915729972082601518315901500043852778300196026149292168735125664946179678951328672825649) := rfl
  have hBridge3 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hInt4 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88317232025 : Int) * (88317232025 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 2287340487577 * 2287340487577 := rfl
  have hBridge8 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P00LogY ^ 2) = (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) := pow_two q11EdgeS003G039082P00LogY
  have hBridge10 : (q11EdgeS003G039082P00LogY ^ 2) = N3.frac (7799933472557685600625) (5231926506108988091330929) := hBridge9.trans hBridge8
  have hInt11 : (3920199542914214521734466202411290520915729972082601518315901500043852778300196026149292168735125664946179678951328672825649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20510195897809218506251267350182167567813446349896369847437697177090868390439116112306347556629431464882042864718962909401187408692909306715578197921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28870512442501618454544640470941296347997350454459635423930595741172686211912168096743728605346775054931640625 : Int) * (7799933472557685600625 : Int) * (20510195897809218506251267350182167567813446349896369847437697177090868390439116112306347556629431464882042864718962909401187408692909306715578197921 : Int) = (225188076370161518269623702592858172813727473690003143420137102017686744500676561613816836449706678312190752215728819370269775390625 : Int) * 3920199542914214521734466202411290520915729972082601518315901500043852778300196026149292168735125664946179678951328672825649 * 5231926506108988091330929 := rfl
  have hBridge15 : (q11EdgeS003G039082P00LogP5 * (q11EdgeS003G039082P00LogY ^ 2)) = N3.frac (225188076370161518269623702592858172813727473690003143420137102017686744500676561613816836449706678312190752215728819370269775390625) (20510195897809218506251267350182167567813446349896369847437697177090868390439116112306347556629431464882042864718962909401187408692909306715578197921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20510195897809218506251267350182167567813446349896369847437697177090868390439116112306347556629431464882042864718962909401187408692909306715578197921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20510195897809218506251267350182167567813446349896369847437697177090868390439116112306347556629431464882042864718962909401187408692909306715578197921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (225188076370161518269623702592858172813727473690003143420137102017686744500676561613816836449706678312190752215728819370269775390625 : Int) * 20510195897809218506251267350182167567813446349896369847437697177090868390439116112306347556629431464882042864718962909401187408692909306715578197921 = (225188076370161518269623702592858172813727473690003143420137102017686744500676561613816836449706678312190752215728819370269775390625 : Int) * 20510195897809218506251267350182167567813446349896369847437697177090868390439116112306347556629431464882042864718962909401187408692909306715578197921 := rfl
  have hBridge19 : (q11EdgeS003G039082P00LogP5 * (q11EdgeS003G039082P00LogY ^ 2)) = q11EdgeS003G039082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P00LogY ^ 2) 5 q11EdgeS003G039082P00LogP5 q11EdgeS003G039082P00LogP6 q11EdgeS003G039082P00LogP5_exact hBridge19
def q11EdgeS003G039082P00LogPositive : QI := ⟨((804598094389 : Rat) / 549755813888), ((402299047195 : Rat) / 274877906944)⟩
theorem q11EdgeS003G039082P00LogPositive_exact : logPos q11EdgeS003G039082P00LogArgument q11EdgeS003G039082P00LogK = q11EdgeS003G039082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082P00LogArgument q11EdgeS003G039082P00LogK q11EdgeS003G039082P00LogDown q11EdgeS003G039082P00LogUp q11EdgeS003G039082P00LogY q11EdgeS003G039082P00LogH0 q11EdgeS003G039082P00LogP6 q11EdgeS003G039082P00LogPositive
    q11EdgeS003G039082P00LogDown_exact q11EdgeS003G039082P00LogUp_exact q11EdgeS003G039082P00LogY_exact q11EdgeS003G039082P00LogH0_exact q11EdgeS003G039082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P00LogDown = N3.frac (1187828859801) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082P00LogUp = N3.frac (593914429901) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G039082P00LogY = N3.frac (88317232025) (2287340487577) := rfl
  have hBridge7 : q11EdgeS003G039082P00LogH0 = N3.frac (247095412799201035306976280610742070914791823293384204829640578663775394657989504459811003271331096948143152667013059531929012) (246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887) := rfl
  have hBridge8 : q11EdgeS003G039082P00LogP6 = N3.frac (225188076370161518269623702592858172813727473690003143420137102017686744500676561613816836449706678312190752215728819370269775390625) (20510195897809218506251267350182167567813446349896369847437697177090868390439116112306347556629431464882042864718962909401187408692909306715578197921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1187828859801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1187828859800 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2287340487577 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2287340487576 rfl
  have hInt15 : (0 : Int) * 2287340487577 ≤ (88317232025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88317232025 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G039082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (564910361434977514716569530590403936491674598984954292366467561880424549750322917214800986834765895910934740751906831384839018520202135799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88317232025 : Int) * (247095412799201035306976280610742070914791823293384204829640578663775394657989504459811003271331096948143152667013059531929012 : Int) * (564910361434977514716569530590403936491674598984954292366467561880424549750322917214800986834765895910934740751906831384839018520202135799 : Int) = (21822782904500192569826441275870416184410673462374612465409492583203915992495604585391900663562182519766928207007589942386512448633009300 : Int) * 2287340487577 * 246972571203595514869271370751911302817690988241203895653901794502762725032912349647405406630312916891609319773933706388015887 := rfl
  have hBridge21 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogH0) = N3.frac (21822782904500192569826441275870416184410673462374612465409492583203915992495604585391900663562182519766928207007589942386512448633009300) (564910361434977514716569530590403936491674598984954292366467561880424549750322917214800986834765895910934740751906831384839018520202135799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (564910361434977514716569530590403936491674598984954292366467561880424549750322917214800986834765895910934740751906831384839018520202135799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (564910361434977514716569530590403936491674598984954292366467561880424549750322917214800986834765895910934740751906831384839018520202135799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (21822782904500192569826441275870416184410673462374612465409492583203915992495604585391900663562182519766928207007589942386512448633009300 : Int) * (564910361434977514716569530590403936491674598984954292366467561880424549750322917214800986834765895910934740751906831384839018520202135799 : Int) = (43645565809000385139652882551740832368821346924749224930818985166407831984991209170783801327124365039533856414015179884773024897266018600 : Int) * 1 * 564910361434977514716569530590403936491674598984954292366467561880424549750322917214800986834765895910934740751906831384839018520202135799 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogH0)) = N3.frac (43645565809000385139652882551740832368821346924749224930818985166407831984991209170783801327124365039533856414015179884773024897266018600) (564910361434977514716569530590403936491674598984954292366467561880424549750322917214800986834765895910934740751906831384839018520202135799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20510195897809218506251267350182167567813446349896369847437697177090868390439116112306347556629431464882042864718962909401187408692909306715578197921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (46913801485194723124214105483239859964333124585748693550260463365177103418621345053455717710172786385591597278978086472267490484502392341885451675694091147727417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88317232025 : Int) * (225188076370161518269623702592858172813727473690003143420137102017686744500676561613816836449706678312190752215728819370269775390625 : Int) * (46913801485194723124214105483239859964333124585748693550260463365177103418621345053455717710172786385591597278978086472267490484502392341885451675694091147727417 : Int) = (19887987590046974595744633051333049356307516398997090540415600496207135867833144661526669990580221951689786049495804994803430140018463134765625 : Int) * 2287340487577 * 20510195897809218506251267350182167567813446349896369847437697177090868390439116112306347556629431464882042864718962909401187408692909306715578197921 := rfl
  have hBridge31 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogP6) = N3.frac (19887987590046974595744633051333049356307516398997090540415600496207135867833144661526669990580221951689786049495804994803430140018463134765625) (46913801485194723124214105483239859964333124585748693550260463365177103418621345053455717710172786385591597278978086472267490484502392341885451675694091147727417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2287340487577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88317232025 : Int) * (88317232025 : Int) * (5231926506108988091330929 : Int) = (7799933472557685600625 : Int) * 2287340487577 * 2287340487577 := rfl
  have hBridge36 : (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) = N3.frac (7799933472557685600625) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G039082P00LogY ^ 2) = (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogY) := pow_two q11EdgeS003G039082P00LogY
  have hBridge38 : (q11EdgeS003G039082P00LogY ^ 2) = N3.frac (7799933472557685600625) (5231926506108988091330929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5231926506108988091330929 - (7799933472557685600625 : Int) * 1) * (5231926506108988091330929 : Int) = (5224126572636430405730304 : Int) * 1 * 5231926506108988091330929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G039082P00LogY ^ 2)) = N3.frac (5224126572636430405730304) (5231926506108988091330929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (46913801485194723124214105483239859964333124585748693550260463365177103418621345053455717710172786385591597278978086472267490484502392341885451675694091147727417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5231926506108988091330929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (46843860798890733577502656363448661560499015717746492818300681386189961830970155579102544452063171142968064628954423037119149662291880483222167802822226494881792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5224126572636430405730304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (19887987590046974595744633051333049356307516398997090540415600496207135867833144661526669990580221951689786049495804994803430140018463134765625 : Int) * 5231926506108988091330929 * (46843860798890733577502656363448661560499015717746492818300681386189961830970155579102544452063171142968064628954423037119149662291880483222167802822226494881792 : Int) = (19887987590046974595744633051333049356307516398997090540415600496207135867833144661526669990580221951689786049495804994803430140018463134765625 : Int) * 46913801485194723124214105483239859964333124585748693550260463365177103418621345053455717710172786385591597278978086472267490484502392341885451675694091147727417 * (5224126572636430405730304 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogP6) / ((1 : Rat) - (q11EdgeS003G039082P00LogY ^ 2))) = N3.frac (19887987590046974595744633051333049356307516398997090540415600496207135867833144661526669990580221951689786049495804994803430140018463134765625) (46843860798890733577502656363448661560499015717746492818300681386189961830970155579102544452063171142968064628954423037119149662291880483222167802822226494881792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (46843860798890733577502656363448661560499015717746492818300681386189961830970155579102544452063171142968064628954423037119149662291880483222167802822226494881792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23421930399445366788751328181724330780249507858873246409150340693094980915485077789551272226031585571484032314477211518559574831145940241611083901411113247440896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (19887987590046974595744633051333049356307516398997090540415600496207135867833144661526669990580221951689786049495804994803430140018463134765625 : Int) * (23421930399445366788751328181724330780249507858873246409150340693094980915485077789551272226031585571484032314477211518559574831145940241611083901411113247440896 : Int) = (19887987590046974595744633051333049356307516398997090540415600496207135867833144661526669990580221951689786049495804994803430140018463134765625 : Int) * 1 * 46843860798890733577502656363448661560499015717746492818300681386189961830970155579102544452063171142968064628954423037119149662291880483222167802822226494881792 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogP6) / ((1 : Rat) - (q11EdgeS003G039082P00LogY ^ 2)))) = N3.frac (19887987590046974595744633051333049356307516398997090540415600496207135867833144661526669990580221951689786049495804994803430140018463134765625) (23421930399445366788751328181724330780249507858873246409150340693094980915485077789551272226031585571484032314477211518559574831145940241611083901411113247440896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G039082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G039082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G039082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G039082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((593914429901 : Int) * 1099511627776 - (1187828859801 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G039082P00LogUp - q11EdgeS003G039082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1187828859801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1187828859801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1187828859801 : Int) = (1 : Int) * 1099511627776 * (1187828859801 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G039082P00LogUp - q11EdgeS003G039082P00LogDown) / q11EdgeS003G039082P00LogDown) = N3.frac (1) (1187828859801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (564910361434977514716569530590403936491674598984954292366467561880424549750322917214800986834765895910934740751906831384839018520202135799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23421930399445366788751328181724330780249507858873246409150340693094980915485077789551272226031585571484032314477211518559574831145940241611083901411113247440896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((43645565809000385139652882551740832368821346924749224930818985166407831984991209170783801327124365039533856414015179884773024897266018600 : Int) * 23421930399445366788751328181724330780249507858873246409150340693094980915485077789551272226031585571484032314477211518559574831145940241611083901411113247440896 - (19887987590046974595744633051333049356307516398997090540415600496207135867833144661526669990580221951689786049495804994803430140018463134765625 : Int) * 564910361434977514716569530590403936491674598984954292366467561880424549750322917214800986834765895910934740751906831384839018520202135799) * (491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816 : Int) = (38001660020091825236093152883531188507064074743506884590165435757826811740726862590291806289531950211269603557477329011517479567158073345780902723763690077864275 : Int) * 564910361434977514716569530590403936491674598984954292366467561880424549750322917214800986834765895910934740751906831384839018520202135799 * 23421930399445366788751328181724330780249507858873246409150340693094980915485077789551272226031585571484032314477211518559574831145940241611083901411113247440896 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogP6) / ((1 : Rat) - (q11EdgeS003G039082P00LogY ^ 2))))) = N3.frac (38001660020091825236093152883531188507064074743506884590165435757826811740726862590291806289531950211269603557477329011517479567158073345780902723763690077864275) (491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G039082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (234537381357361174852265306385140870277995903509301268859938218381402301418870274343765600560504578114111270238886567063212905623466846978107815708939255808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((38001660020091825236093152883531188507064074743506884590165435757826811740726862590291806289531950211269603557477329011517479567158073345780902723763690077864275 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816) * (234537381357361174852265306385140870277995903509301268859938218381402301418870274343765600560504578114111270238886567063212905623466846978107815708939255808000000000000000000000 : Int) = (343258452818517050364862778517265387377819342886029498539407649418055031707113717213751788264487310496817494306904781133149825824166930355730134837853519399969751640333179547247 : Int) * 491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogP6) / ((1 : Rat) - (q11EdgeS003G039082P00LogY ^ 2))))) + ((q11EdgeS003G039082P00LogK : Rat) * L2.lo)) = N3.frac (343258452818517050364862778517265387377819342886029498539407649418055031707113717213751788264487310496817494306904781133149825824166930355730134837853519399969751640333179547247) (234537381357361174852265306385140870277995903509301268859938218381402301418870274343765600560504578114111270238886567063212905623466846978107815708939255808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (564910361434977514716569530590403936491674598984954292366467561880424549750322917214800986834765895910934740751906831384839018520202135799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23421930399445366788751328181724330780249507858873246409150340693094980915485077789551272226031585571484032314477211518559574831145940241611083901411113247440896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((43645565809000385139652882551740832368821346924749224930818985166407831984991209170783801327124365039533856414015179884773024897266018600 : Int) * 23421930399445366788751328181724330780249507858873246409150340693094980915485077789551272226031585571484032314477211518559574831145940241611083901411113247440896 + (19887987590046974595744633051333049356307516398997090540415600496207135867833144661526669990580221951689786049495804994803430140018463134765625 : Int) * 564910361434977514716569530590403936491674598984954292366467561880424549750322917214800986834765895910934740751906831384839018520202135799) * (491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816 : Int) = (38001660020091826071388631665504121528338662899494957555081124515704614438182083430991512738524025995389743161846650982488493645981883127524968604539141738020525 : Int) * 564910361434977514716569530590403936491674598984954292366467561880424549750322917214800986834765895910934740751906831384839018520202135799 * 23421930399445366788751328181724330780249507858873246409150340693094980915485077789551272226031585571484032314477211518559574831145940241611083901411113247440896 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogP6) / ((1 : Rat) - (q11EdgeS003G039082P00LogY ^ 2))))) = N3.frac (38001660020091826071388631665504121528338662899494957555081124515704614438182083430991512738524025995389743161846650982488493645981883127524968604539141738020525) (491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1187828859801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((38001660020091826071388631665504121528338662899494957555081124515704614438182083430991512738524025995389743161846650982488493645981883127524968604539141738020525 : Int) * 1187828859801 + (1 : Int) * 491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816) * (491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816 : Int) = (38001660020505909745421232080429437768244089071853170398415830603259823078236915167102132368583014478906132892620599541903052074216442269885545711921081932922541 : Int) * 491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816 * 1187828859801 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogP6) / ((1 : Rat) - (q11EdgeS003G039082P00LogY ^ 2))))) + ((q11EdgeS003G039082P00LogUp - q11EdgeS003G039082P00LogDown) / q11EdgeS003G039082P00LogDown)) = N3.frac (38001660020505909745421232080429437768244089071853170398415830603259823078236915167102132368583014478906132892620599541903052074216442269885545711921081932922541) (491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G039082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (234537381357361174852265306385140870277995903509301268859938218381402301418870274343765600560504578114111270238886567063212905623466846978107815708939255808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((38001660020505909745421232080429437768244089071853170398415830603259823078236915167102132368583014478906132892620599541903052074216442269885545711921081932922541 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816) * (234537381357361174852265306385140870277995903509301268859938218381402301418870274343765600560504578114111270238886567063212905623466846978107815708939255808000000000000000000000 : Int) = (343258452818714501246015789969785259407270508138704892455070831760348622103372246345603134889577641352567426962542806953113234229597920483238367493886807089753768976157796340113 : Int) * 491860538388352702563777891816210946385239665036338174592157154554994599225186633580576716746663297001164678604021441889751071454064745073832761929633378196258816 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogP6) / ((1 : Rat) - (q11EdgeS003G039082P00LogY ^ 2))))) + ((q11EdgeS003G039082P00LogUp - q11EdgeS003G039082P00LogDown) / q11EdgeS003G039082P00LogDown)) + ((q11EdgeS003G039082P00LogK : Rat) * L2.hi)) = N3.frac (343258452818714501246015789969785259407270508138704892455070831760348622103372246345603134889577641352567426962542806953113234229597920483238367493886807089753768976157796340113) (234537381357361174852265306385140870277995903509301268859938218381402301418870274343765600560504578114111270238886567063212905623466846978107815708939255808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (234537381357361174852265306385140870277995903509301268859938218381402301418870274343765600560504578114111270238886567063212905623466846978107815708939255808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1609196188778 : Int) * 234537381357361174852265306385140870277995903509301268859938218381402301418870274343765600560504578114111270238886567063212905623466846978107815708939255808000000000000000000000 ≤ (343258452818517050364862778517265387377819342886029498539407649418055031707113717213751788264487310496817494306904781133149825824166930355730134837853519399969751640333179547247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121026153586660087709473133976244730812742265405044986575579597831868048047500619773069084603487583945807491564266849154408277970443843744840345965935508601180338975219669532672 rfl
  have hInt114 : (343258452818517050364862778517265387377819342886029498539407649418055031707113717213751788264487310496817494306904781133149825824166930355730134837853519399969751640333179547247 : Int) * 1099511627776 < ((1609196188778 : Int)+1) * 234537381357361174852265306385140870277995903509301268859938218381402301418870274343765600560504578114111270238886567063212905623466846978107815708939255808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113511227770701087142792172408896139465253638104256282284358620549534253371369654570696515957016994168303778674619717908804627653023003233267469743003747206819661024780330467327 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogP6) / ((1 : Rat) - (q11EdgeS003G039082P00LogY ^ 2))))) + ((q11EdgeS003G039082P00LogK : Rat) * L2.lo))) = N3.frac (1609196188778) 1099511627776 := root129_rdn_cert (1609196188778 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (234537381357361174852265306385140870277995903509301268859938218381402301418870274343765600560504578114111270238886567063212905623466846978107815708939255808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1609196188780 : Int)-1) * 234537381357361174852265306385140870277995903509301268859938218381402301418870274343765600560504578114111270238886567063212905623466846978107815708939255808000000000000000000000 < (343258452818714501246015789969785259407270508138704892455070831760348622103372246345603134889577641352567426962542806953113234229597920483238367493886807089753768976157796340113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103588311971652054741702459680167179403839065048575797443167365332081972514020601639977166286990509234640454476464574703703886278939679242812585292323679574307588150739953778687 rfl
  have hInt118 : (343258452818714501246015789969785259407270508138704892455070831760348622103372246345603134889577641352567426962542806953113234229597920483238367493886807089753768976157796340113 : Int) * 1099511627776 ≤ (1609196188780 : Int) * 234537381357361174852265306385140870277995903509301268859938218381402301418870274343765600560504578114111270238886567063212905623466846978107815708939255808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130949069385709120110562846704973690874156838460725471416770853049320328904849672703788434273514068879470815762421992359509019344527167735295230416615576233692411849260046221312 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogP6) / ((1 : Rat) - (q11EdgeS003G039082P00LogY ^ 2))))) + ((q11EdgeS003G039082P00LogUp - q11EdgeS003G039082P00LogDown) / q11EdgeS003G039082P00LogDown)) + ((q11EdgeS003G039082P00LogK : Rat) * L2.hi))) = N3.frac (1609196188780) 1099511627776 := root129_rup_cert (1609196188780 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G039082P00LogPositive.lo = N3.frac (804598094389) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G039082P00LogPositive.hi = N3.frac (402299047195) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1609196188778 : Int) * 549755813888 = (804598094389 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogP6) / ((1 : Rat) - (q11EdgeS003G039082P00LogY ^ 2))))) + ((q11EdgeS003G039082P00LogK : Rat) * L2.lo))) = q11EdgeS003G039082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1609196188780 : Int) * 274877906944 = (402299047195 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P00LogY * q11EdgeS003G039082P00LogP6) / ((1 : Rat) - (q11EdgeS003G039082P00LogY ^ 2))))) + ((q11EdgeS003G039082P00LogUp - q11EdgeS003G039082P00LogDown) / q11EdgeS003G039082P00LogDown)) + ((q11EdgeS003G039082P00LogK : Rat) * L2.hi))) = q11EdgeS003G039082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G039082P00LogValue : QI := ⟨((804598094389 : Rat) / 549755813888), ((402299047195 : Rat) / 274877906944)⟩
theorem q11EdgeS003G039082P00LogValue_exact : logI q11EdgeS003G039082P00LogArgument = q11EdgeS003G039082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082P00LogArgument q11EdgeS003G039082P00LogK q11EdgeS003G039082P00LogPositive q11EdgeS003G039082P00LogValue q11EdgeS003G039082P00LogK_exact q11EdgeS003G039082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P00LogArgument = N3.frac (121642357547616897146325549205016266509592081) (28149506860782284146139968527831702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt7 : (0 : Int) * 28149506860782284146139968527831702025000000 < (121642357547616897146325549205016266509592081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121642357547616897146325549205016266509592080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P00LogPositive.lo = N3.frac (804598094389) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G039082P00LogPositive.hi = N3.frac (402299047195) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G039082P00LogValue.lo = N3.frac (804598094389) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G039082P00LogValue.hi = N3.frac (402299047195) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (804598094389 : Int) * 549755813888 = (804598094389 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G039082P00LogPositive.lo = q11EdgeS003G039082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402299047195 : Int) * 274877906944 = (402299047195 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G039082P00LogPositive.hi = q11EdgeS003G039082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082P00AtanMagnitude : Rat := ((10659694523907790355991 : Rat) / 2830772015650000000000)
def q11EdgeS003G039082P00AtanReduced : Rat := ((2830772015650000000000 : Rat) / 10659694523907790355991)
def q11EdgeS003G039082P00AtanRatio : Rat := ((663393538692209644009 : Rat) / 45469550111281161423964)
def q11EdgeS003G039082P00AtanDown : Rat := ((8020850303 : Rat) / 549755813888)
def q11EdgeS003G039082P00AtanUp : Rat := ((16041700607 : Rat) / 1099511627776)
def q11EdgeS003G039082P00AtanIndex : Nat := 1
theorem q11EdgeS003G039082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082P00AtanArgument = q11EdgeS003G039082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082P00AtanArgument = N3.frac (10659694523907790355991) (2830772015650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (0 : Int) * 2830772015650000000000 ≤ (10659694523907790355991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10659694523907790355991 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082P00AtanMagnitude = N3.frac (10659694523907790355991) (2830772015650000000000) := rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10659694523907790355991 : Int) * 2830772015650000000000 = (10659694523907790355991 : Int) * 2830772015650000000000 := rfl
  have hBridge11 : q11EdgeS003G039082P00AtanArgument = q11EdgeS003G039082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082P00AtanMagnitude = q11EdgeS003G039082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G039082P00AtanMagnitude = N3.frac (10659694523907790355991) (2830772015650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (1 : Int) * 2830772015650000000000 < (10659694523907790355991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7828922508257790355990 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10659694523907790355991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10659694523907790355991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2830772015650000000000 * (10659694523907790355991 : Int) = (2830772015650000000000 : Int) * 1 * (10659694523907790355991 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082P00AtanMagnitude) = N3.frac (2830772015650000000000) (10659694523907790355991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082P00AtanReduced = N3.frac (2830772015650000000000) (10659694523907790355991) := rfl
  have hInt14 : (10659694523907790355991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10659694523907790355991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2830772015650000000000 : Int) * 10659694523907790355991 = (2830772015650000000000 : Int) * 10659694523907790355991 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082P00AtanMagnitude) = q11EdgeS003G039082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082P00AtanIndex_exact : atIdx q11EdgeS003G039082P00AtanReduced = q11EdgeS003G039082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G039082P00AtanReduced = N3.frac (2830772015650000000000) (10659694523907790355991) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10659694523907790355991 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10659694523907790355990 rfl
  have hInt12 : (1 : Int) * 10659694523907790355991 ≤ (2830772015650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11986481601292209644009 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10659694523907790355991 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10659694523907790355990 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2830772015650000000000 : Int) * 8 < (3 : Int) * 10659694523907790355991 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9332907446523371067972 rfl
  have hBridge25 : q11EdgeS003G039082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G039082P00AtanIndex]
theorem q11EdgeS003G039082P00AtanRatio_exact : (q11EdgeS003G039082P00AtanReduced - (q11EdgeS003G039082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082P00AtanReduced * ((q11EdgeS003G039082P00AtanIndex : Rat) / 4)) = q11EdgeS003G039082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G039082P00AtanReduced = N3.frac (2830772015650000000000) (10659694523907790355991) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G039082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G039082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G039082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10659694523907790355991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42638778095631161423964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2830772015650000000000 : Int) * 4 - (1 : Int) * 10659694523907790355991) * (42638778095631161423964 : Int) = (663393538692209644009 : Int) * 10659694523907790355991 * 4 := rfl
  have hBridge16 : (q11EdgeS003G039082P00AtanReduced - ((q11EdgeS003G039082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (663393538692209644009) (42638778095631161423964) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10659694523907790355991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10659694523907790355991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2830772015650000000000 : Int) * (1 : Int) * (10659694523907790355991 : Int) = (707693003912500000000 : Int) * 10659694523907790355991 * 4 := rfl
  have hBridge22 : (q11EdgeS003G039082P00AtanReduced * ((q11EdgeS003G039082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (707693003912500000000) (10659694523907790355991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10659694523907790355991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10659694523907790355991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10659694523907790355991 + (707693003912500000000 : Int) * 1) * (10659694523907790355991 : Int) = (11367387527820290355991 : Int) * 1 * 10659694523907790355991 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082P00AtanReduced * ((q11EdgeS003G039082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11367387527820290355991) (10659694523907790355991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (42638778095631161423964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10659694523907790355991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45469550111281161423964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11367387527820290355991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (663393538692209644009 : Int) * 10659694523907790355991 * (45469550111281161423964 : Int) = (663393538692209644009 : Int) * 42638778095631161423964 * (11367387527820290355991 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P00AtanReduced - ((q11EdgeS003G039082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P00AtanReduced * ((q11EdgeS003G039082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (663393538692209644009) (45469550111281161423964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082P00AtanRatio = N3.frac (663393538692209644009) (45469550111281161423964) := rfl
  have hInt35 : (45469550111281161423964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (45469550111281161423964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (663393538692209644009 : Int) * 45469550111281161423964 = (663393538692209644009 : Int) * 45469550111281161423964 := rfl
  have hBridge38 : ((q11EdgeS003G039082P00AtanReduced - ((q11EdgeS003G039082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P00AtanReduced * ((q11EdgeS003G039082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082P00AtanDown_exact : rdn q11EdgeS003G039082P00AtanRatio = q11EdgeS003G039082P00AtanDown := by
  have hBridge1 : q11EdgeS003G039082P00AtanRatio = N3.frac (663393538692209644009) (45469550111281161423964) := rfl
  have hInt2 : 0 < (45469550111281161423964 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16041700606 : Int) * 45469550111281161423964 ≤ (663393538692209644009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8865889283393954671800 rfl
  have hInt4 : (663393538692209644009 : Int) * 1099511627776 < ((16041700606 : Int)+1) * 45469550111281161423964 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36603660827887206752163 rfl
  have hBridge5 : (rdn q11EdgeS003G039082P00AtanRatio) = N3.frac (16041700606) 1099511627776 := root129_rdn_cert (16041700606 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16041700606 : Int) * 549755813888 = (8020850303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082P00AtanRatio) = q11EdgeS003G039082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082P00AtanUp_exact : rup q11EdgeS003G039082P00AtanRatio = q11EdgeS003G039082P00AtanUp := by
  have hBridge1 : q11EdgeS003G039082P00AtanRatio = N3.frac (663393538692209644009) (45469550111281161423964) := rfl
  have hInt2 : 0 < (45469550111281161423964 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16041700607 : Int)-1) * 45469550111281161423964 < (663393538692209644009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8865889283393954671799 rfl
  have hInt4 : (663393538692209644009 : Int) * 1099511627776 ≤ (16041700607 : Int) * 45469550111281161423964 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36603660827887206752164 rfl
  have hBridge5 : (rup q11EdgeS003G039082P00AtanRatio) = N3.frac (16041700607) 1099511627776 := root129_rup_cert (16041700607 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P00AtanUp = N3.frac (16041700607) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16041700607 : Int) * 1099511627776 = (16041700607 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082P00AtanRatio) = q11EdgeS003G039082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082P00AtanH0 : Rat := ((8737168987896765354347782389903309556258367371774268445753470464794890201634316812456924208698793758436494610940742621637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G039082P00AtanH1 : Rat := ((9635742131088884865179433342494090705829728333331356742447616706914080621976142214924952455775547 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G039082P00AtanH2 : Rat := ((19128732477903859629666355141503660501213214545680273868498864697116957637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G039082P00AtanH3 : Rat := ((9041544471414192585823859662091921477357180672575 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G039082P00AtanH4 : Rat := ((3323966997583982013715703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G039082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P00AtanP1 : Rat := ((64334039583135191809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G039082P00AtanP2 : Rat := ((4138868649084405684272025028119220692481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G039082P00AtanP3 : Rat := ((266270139499593433139869765696735249984830037788509739088129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G039082P00AtanP4 : Rat := ((17130233694373773281868877872789400690044403584452887732442860402451649169935361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G039082P00AtanP5 : Rat := ((1102057132562198521994555348815957863116586645185132113988542364584890566229192514611711372866658049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G039082P00AtanP6 : Rat := ((70899787189132947020874256344415775573559636326771971510891171642070872299053523174872704182034467298375270584428720641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G039082P00AtanH6_exact : hsum (-q11EdgeS003G039082P00AtanDown ^ 2) 6 0 = q11EdgeS003G039082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8020850303 : Int) * (8020850303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (64334039583135191809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00AtanDown ^ 2) = (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) := pow_two q11EdgeS003G039082P00AtanDown
  have hBridge8 : (q11EdgeS003G039082P00AtanDown ^ 2) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P00AtanDown ^ 2)) = N3.frac (-64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082P00AtanH5_exact : hsum (-q11EdgeS003G039082P00AtanDown ^ 2) 5 1 = q11EdgeS003G039082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8020850303 : Int) * (8020850303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (64334039583135191809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00AtanDown ^ 2) = (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) := pow_two q11EdgeS003G039082P00AtanDown
  have hBridge8 : (q11EdgeS003G039082P00AtanDown ^ 2) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P00AtanDown ^ 2)) = N3.frac (-64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-64334039583135191809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH6)) = q11EdgeS003G039082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P00AtanDown ^ 2) 5 0 q11EdgeS003G039082P00AtanH6 q11EdgeS003G039082P00AtanH5 q11EdgeS003G039082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7f4eacaf6833518b : q11EdgeS003G039082P00AtanH4 = N3.frac (3323966997583982013715703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P00AtanH4_exact : hsum (-q11EdgeS003G039082P00AtanDown ^ 2) 4 2 = q11EdgeS003G039082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8020850303 : Int) * (8020850303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (64334039583135191809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00AtanDown ^ 2) = (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) := pow_two q11EdgeS003G039082P00AtanDown
  have hBridge8 : (q11EdgeS003G039082P00AtanDown ^ 2) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P00AtanDown ^ 2)) = N3.frac (-64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P00AtanH4 = N3.frac (3323966997583982013715703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7f4eacaf6833518b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-64334039583135191809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-64334039583135191809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH5) = N3.frac (-64334039583135191809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-64334039583135191809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323966997583982013715703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH5)) = N3.frac (3323966997583982013715703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323966997583982013715703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323966997583982013715703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH5)) = q11EdgeS003G039082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P00AtanDown ^ 2) 4 1 q11EdgeS003G039082P00AtanH5 q11EdgeS003G039082P00AtanH4 q11EdgeS003G039082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1da8b2721fe893de : q11EdgeS003G039082P00AtanH3 = N3.frac (9041544471414192585823859662091921477357180672575) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P00AtanH3_exact : hsum (-q11EdgeS003G039082P00AtanDown ^ 2) 3 3 = q11EdgeS003G039082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8020850303 : Int) * (8020850303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (64334039583135191809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00AtanDown ^ 2) = (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) := pow_two q11EdgeS003G039082P00AtanDown
  have hBridge8 : (q11EdgeS003G039082P00AtanDown ^ 2) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P00AtanDown ^ 2)) = N3.frac (-64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P00AtanH3 = N3.frac (9041544471414192585823859662091921477357180672575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1da8b2721fe893de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P00AtanH4 = N3.frac (3323966997583982013715703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7f4eacaf6833518b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-64334039583135191809 : Int) * (3323966997583982013715703 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-213844224395602937348605762868529537700276727 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH4) = N3.frac (-213844224395602937348605762868529537700276727) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-213844224395602937348605762868529537700276727 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041544471414192585823859662091921477357180672575 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH4)) = N3.frac (9041544471414192585823859662091921477357180672575) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041544471414192585823859662091921477357180672575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041544471414192585823859662091921477357180672575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH4)) = q11EdgeS003G039082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P00AtanDown ^ 2) 3 2 q11EdgeS003G039082P00AtanH4 q11EdgeS003G039082P00AtanH3 q11EdgeS003G039082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f4494f093698b910 : q11EdgeS003G039082P00AtanH2 = N3.frac (19128732477903859629666355141503660501213214545680273868498864697116957637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P00AtanH2_exact : hsum (-q11EdgeS003G039082P00AtanDown ^ 2) 2 4 = q11EdgeS003G039082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8020850303 : Int) * (8020850303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (64334039583135191809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00AtanDown ^ 2) = (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) := pow_two q11EdgeS003G039082P00AtanDown
  have hBridge8 : (q11EdgeS003G039082P00AtanDown ^ 2) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P00AtanDown ^ 2)) = N3.frac (-64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P00AtanH2 = N3.frac (19128732477903859629666355141503660501213214545680273868498864697116957637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f4494f093698b910
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P00AtanH3 = N3.frac (9041544471414192585823859662091921477357180672575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1da8b2721fe893de
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-64334039583135191809 : Int) * (9041544471414192585823859662091921477357180672575 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-581679079916637820557621745650810596251905035207532482330490250938175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH3) = N3.frac (-581679079916637820557621745650810596251905035207532482330490250938175) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-581679079916637820557621745650810596251905035207532482330490250938175 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19128732477903859629666355141503660501213214545680273868498864697116957637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH3)) = N3.frac (19128732477903859629666355141503660501213214545680273868498864697116957637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19128732477903859629666355141503660501213214545680273868498864697116957637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19128732477903859629666355141503660501213214545680273868498864697116957637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH3)) = q11EdgeS003G039082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P00AtanDown ^ 2) 2 3 q11EdgeS003G039082P00AtanH3 q11EdgeS003G039082P00AtanH2 q11EdgeS003G039082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_949f47116aa7db9d : q11EdgeS003G039082P00AtanH1 = N3.frac (9635742131088884865179433342494090705829728333331356742447616706914080621976142214924952455775547) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P00AtanH1_exact : hsum (-q11EdgeS003G039082P00AtanDown ^ 2) 1 5 = q11EdgeS003G039082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8020850303 : Int) * (8020850303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (64334039583135191809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00AtanDown ^ 2) = (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) := pow_two q11EdgeS003G039082P00AtanDown
  have hBridge8 : (q11EdgeS003G039082P00AtanDown ^ 2) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P00AtanDown ^ 2)) = N3.frac (-64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P00AtanH1 = N3.frac (9635742131088884865179433342494090705829728333331356742447616706914080621976142214924952455775547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_949f47116aa7db9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P00AtanH2 = N3.frac (19128732477903859629666355141503660501213214545680273868498864697116957637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f4494f093698b910
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-64334039583135191809 : Int) * (19128732477903859629666355141503660501213214545680273868498864697116957637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1230628632408670626230995888068248725442460894947746961887422127574781448232141623958522395333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH2) = N3.frac (-1230628632408670626230995888068248725442460894947746961887422127574781448232141623958522395333) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1230628632408670626230995888068248725442460894947746961887422127574781448232141623958522395333 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635742131088884865179433342494090705829728333331356742447616706914080621976142214924952455775547 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH2)) = N3.frac (9635742131088884865179433342494090705829728333331356742447616706914080621976142214924952455775547) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635742131088884865179433342494090705829728333331356742447616706914080621976142214924952455775547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635742131088884865179433342494090705829728333331356742447616706914080621976142214924952455775547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH2)) = q11EdgeS003G039082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P00AtanDown ^ 2) 1 4 q11EdgeS003G039082P00AtanH2 q11EdgeS003G039082P00AtanH1 q11EdgeS003G039082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d00fe58d4dca6b34 : q11EdgeS003G039082P00AtanH0 = N3.frac (8737168987896765354347782389903309556258367371774268445753470464794890201634316812456924208698793758436494610940742621637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P00AtanH0_exact : hsum (-q11EdgeS003G039082P00AtanDown ^ 2) 0 6 = q11EdgeS003G039082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8020850303 : Int) * (8020850303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (64334039583135191809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P00AtanDown ^ 2) = (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) := pow_two q11EdgeS003G039082P00AtanDown
  have hBridge8 : (q11EdgeS003G039082P00AtanDown ^ 2) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P00AtanDown ^ 2)) = N3.frac (-64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P00AtanH0 = N3.frac (8737168987896765354347782389903309556258367371774268445753470464794890201634316812456924208698793758436494610940742621637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d00fe58d4dca6b34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P00AtanH1 = N3.frac (9635742131088884865179433342494090705829728333331356742447616706914080621976142214924952455775547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_949f47116aa7db9d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-64334039583135191809 : Int) * (9635742131088884865179433342494090705829728333331356742447616706914080621976142214924952455775547 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-619906215674355767217542704538241156115608844149007330743080530641058412904612730303475984485134068783212189696894523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH1) = N3.frac (-619906215674355767217542704538241156115608844149007330743080530641058412904612730303475984485134068783212189696894523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-619906215674355767217542704538241156115608844149007330743080530641058412904612730303475984485134068783212189696894523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737168987896765354347782389903309556258367371774268445753470464794890201634316812456924208698793758436494610940742621637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH1)) = N3.frac (8737168987896765354347782389903309556258367371774268445753470464794890201634316812456924208698793758436494610940742621637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737168987896765354347782389903309556258367371774268445753470464794890201634316812456924208698793758436494610940742621637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737168987896765354347782389903309556258367371774268445753470464794890201634316812456924208698793758436494610940742621637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P00AtanDown ^ 2)) * q11EdgeS003G039082P00AtanH1)) = q11EdgeS003G039082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P00AtanDown ^ 2) 0 5 q11EdgeS003G039082P00AtanH1 q11EdgeS003G039082P00AtanH0 q11EdgeS003G039082P00AtanH1_exact hBridge33
theorem q11EdgeS003G039082P00AtanP0_exact : (q11EdgeS003G039082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G039082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_179bd0612fc561a7 : q11EdgeS003G039082P00AtanP1 = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P00AtanP1_exact : (q11EdgeS003G039082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G039082P00AtanP1 = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_179bd0612fc561a7
  have hBridge2 : q11EdgeS003G039082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8020850303 : Int) * (8020850303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (64334039583135191809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P00AtanDown ^ 2) = (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) := pow_two q11EdgeS003G039082P00AtanDown
  have hBridge10 : (q11EdgeS003G039082P00AtanDown ^ 2) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (64334039583135191809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (64334039583135191809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P00AtanP0 * (q11EdgeS003G039082P00AtanDown ^ 2)) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64334039583135191809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (64334039583135191809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P00AtanP0 * (q11EdgeS003G039082P00AtanDown ^ 2)) = q11EdgeS003G039082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P00AtanDown ^ 2) 0 q11EdgeS003G039082P00AtanP0 q11EdgeS003G039082P00AtanP1 q11EdgeS003G039082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0223cd9f5c84deac : q11EdgeS003G039082P00AtanP2 = N3.frac (4138868649084405684272025028119220692481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P00AtanP2_exact : (q11EdgeS003G039082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G039082P00AtanP2 = N3.frac (4138868649084405684272025028119220692481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0223cd9f5c84deac
  have hBridge2 : q11EdgeS003G039082P00AtanP1 = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_179bd0612fc561a7
  have hBridge3 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8020850303 : Int) * (8020850303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (64334039583135191809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P00AtanDown ^ 2) = (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) := pow_two q11EdgeS003G039082P00AtanDown
  have hBridge10 : (q11EdgeS003G039082P00AtanDown ^ 2) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64334039583135191809 : Int) * (64334039583135191809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4138868649084405684272025028119220692481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P00AtanP1 * (q11EdgeS003G039082P00AtanDown ^ 2)) = N3.frac (4138868649084405684272025028119220692481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4138868649084405684272025028119220692481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4138868649084405684272025028119220692481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P00AtanP1 * (q11EdgeS003G039082P00AtanDown ^ 2)) = q11EdgeS003G039082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P00AtanDown ^ 2) 1 q11EdgeS003G039082P00AtanP1 q11EdgeS003G039082P00AtanP2 q11EdgeS003G039082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b88da33cfeb80028 : q11EdgeS003G039082P00AtanP3 = N3.frac (266270139499593433139869765696735249984830037788509739088129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P00AtanP3_exact : (q11EdgeS003G039082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G039082P00AtanP3 = N3.frac (266270139499593433139869765696735249984830037788509739088129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b88da33cfeb80028
  have hBridge2 : q11EdgeS003G039082P00AtanP2 = N3.frac (4138868649084405684272025028119220692481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0223cd9f5c84deac
  have hBridge3 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8020850303 : Int) * (8020850303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (64334039583135191809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P00AtanDown ^ 2) = (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) := pow_two q11EdgeS003G039082P00AtanDown
  have hBridge10 : (q11EdgeS003G039082P00AtanDown ^ 2) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4138868649084405684272025028119220692481 : Int) * (64334039583135191809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (266270139499593433139869765696735249984830037788509739088129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P00AtanP2 * (q11EdgeS003G039082P00AtanDown ^ 2)) = N3.frac (266270139499593433139869765696735249984830037788509739088129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (266270139499593433139869765696735249984830037788509739088129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (266270139499593433139869765696735249984830037788509739088129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P00AtanP2 * (q11EdgeS003G039082P00AtanDown ^ 2)) = q11EdgeS003G039082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P00AtanDown ^ 2) 2 q11EdgeS003G039082P00AtanP2 q11EdgeS003G039082P00AtanP3 q11EdgeS003G039082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b39cff250b5f576e : q11EdgeS003G039082P00AtanP4 = N3.frac (17130233694373773281868877872789400690044403584452887732442860402451649169935361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P00AtanP4_exact : (q11EdgeS003G039082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G039082P00AtanP4 = N3.frac (17130233694373773281868877872789400690044403584452887732442860402451649169935361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b39cff250b5f576e
  have hBridge2 : q11EdgeS003G039082P00AtanP3 = N3.frac (266270139499593433139869765696735249984830037788509739088129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b88da33cfeb80028
  have hBridge3 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8020850303 : Int) * (8020850303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (64334039583135191809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P00AtanDown ^ 2) = (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) := pow_two q11EdgeS003G039082P00AtanDown
  have hBridge10 : (q11EdgeS003G039082P00AtanDown ^ 2) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (266270139499593433139869765696735249984830037788509739088129 : Int) * (64334039583135191809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (17130233694373773281868877872789400690044403584452887732442860402451649169935361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P00AtanP3 * (q11EdgeS003G039082P00AtanDown ^ 2)) = N3.frac (17130233694373773281868877872789400690044403584452887732442860402451649169935361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17130233694373773281868877872789400690044403584452887732442860402451649169935361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (17130233694373773281868877872789400690044403584452887732442860402451649169935361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P00AtanP3 * (q11EdgeS003G039082P00AtanDown ^ 2)) = q11EdgeS003G039082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P00AtanDown ^ 2) 3 q11EdgeS003G039082P00AtanP3 q11EdgeS003G039082P00AtanP4 q11EdgeS003G039082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_44f6adacf161035a : q11EdgeS003G039082P00AtanP5 = N3.frac (1102057132562198521994555348815957863116586645185132113988542364584890566229192514611711372866658049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P00AtanP5_exact : (q11EdgeS003G039082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G039082P00AtanP5 = N3.frac (1102057132562198521994555348815957863116586645185132113988542364584890566229192514611711372866658049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_44f6adacf161035a
  have hBridge2 : q11EdgeS003G039082P00AtanP4 = N3.frac (17130233694373773281868877872789400690044403584452887732442860402451649169935361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b39cff250b5f576e
  have hBridge3 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8020850303 : Int) * (8020850303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (64334039583135191809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P00AtanDown ^ 2) = (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) := pow_two q11EdgeS003G039082P00AtanDown
  have hBridge10 : (q11EdgeS003G039082P00AtanDown ^ 2) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17130233694373773281868877872789400690044403584452887732442860402451649169935361 : Int) * (64334039583135191809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1102057132562198521994555348815957863116586645185132113988542364584890566229192514611711372866658049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P00AtanP4 * (q11EdgeS003G039082P00AtanDown ^ 2)) = N3.frac (1102057132562198521994555348815957863116586645185132113988542364584890566229192514611711372866658049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1102057132562198521994555348815957863116586645185132113988542364584890566229192514611711372866658049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1102057132562198521994555348815957863116586645185132113988542364584890566229192514611711372866658049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P00AtanP4 * (q11EdgeS003G039082P00AtanDown ^ 2)) = q11EdgeS003G039082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P00AtanDown ^ 2) 4 q11EdgeS003G039082P00AtanP4 q11EdgeS003G039082P00AtanP5 q11EdgeS003G039082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_65e2cae6c454fdb8 : q11EdgeS003G039082P00AtanP6 = N3.frac (70899787189132947020874256344415775573559636326771971510891171642070872299053523174872704182034467298375270584428720641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P00AtanP6_exact : (q11EdgeS003G039082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G039082P00AtanP6 = N3.frac (70899787189132947020874256344415775573559636326771971510891171642070872299053523174872704182034467298375270584428720641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_65e2cae6c454fdb8
  have hBridge2 : q11EdgeS003G039082P00AtanP5 = N3.frac (1102057132562198521994555348815957863116586645185132113988542364584890566229192514611711372866658049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_44f6adacf161035a
  have hBridge3 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8020850303 : Int) * (8020850303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (64334039583135191809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P00AtanDown ^ 2) = (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanDown) := pow_two q11EdgeS003G039082P00AtanDown
  have hBridge10 : (q11EdgeS003G039082P00AtanDown ^ 2) = N3.frac (64334039583135191809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1102057132562198521994555348815957863116586645185132113988542364584890566229192514611711372866658049 : Int) * (64334039583135191809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (70899787189132947020874256344415775573559636326771971510891171642070872299053523174872704182034467298375270584428720641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P00AtanP5 * (q11EdgeS003G039082P00AtanDown ^ 2)) = N3.frac (70899787189132947020874256344415775573559636326771971510891171642070872299053523174872704182034467298375270584428720641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70899787189132947020874256344415775573559636326771971510891171642070872299053523174872704182034467298375270584428720641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (70899787189132947020874256344415775573559636326771971510891171642070872299053523174872704182034467298375270584428720641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P00AtanP5 * (q11EdgeS003G039082P00AtanDown ^ 2)) = q11EdgeS003G039082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P00AtanDown ^ 2) 5 q11EdgeS003G039082P00AtanP5 q11EdgeS003G039082P00AtanP6 q11EdgeS003G039082P00AtanP5_exact hBridge19
def q11EdgeS003G039082P00AtanSeries : QI := ⟨((275343076525726249980991632734521703567409632466742338280689448847670024740650800387564989387576771405398122361180575568819760273079037987267248964401145097 : Rat) / (45045 * 2 ^ 507)), ((275343076542891675206701612489217073814724345560253681142342817277720504237630022660987276660467719160320500247256437318949902987084831783712803640982592247 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G039082P00AtanShifted : QI := ⟨((467202053826687452145431526194521141041795532934053827660841673235626651327442874495093407718731712189395325111121289571735948627344302734497755260810630490238589021658297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((467202053828324474665826533234302891543829644943700504586255054861454154720444582177745901774365960968506224523384575404751269932596037974145598016584695076658869381161799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G039082P00AtanPositive : QI := ⟨((2360113983581404154481264363721922506030564009100724124062155873687449306483742631275453066450717944242269755212681476158997413595203290078479374148773574472106379609578681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2360113983583041177010658997222439224216603500132196924267085773926802801908133185373870352184760918932313082683344441725829976763646306043140045964673945670470457791669063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G039082P00AtanValue : QI := ⟨((90106960937 : Rat) / 68719476736), ((720855687497 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_447248a264f56bc3 : q11EdgeS003G039082P00AtanSeries.lo = N3.frac (275343076525726249980991632734521703567409632466742338280689448847670024740650800387564989387576771405398122361180575568819760273079037987267248964401145097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb268dfd28d387a4 : q11EdgeS003G039082P00AtanSeries.hi = N3.frac (275343076542891675206701612489217073814724345560253681142342817277720504237630022660987276660467719160320500247256437318949902987084831783712803640982592247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P00AtanSeries_exact : atser q11EdgeS003G039082P00AtanRatio = q11EdgeS003G039082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082P00AtanRatio q11EdgeS003G039082P00AtanDown q11EdgeS003G039082P00AtanUp q11EdgeS003G039082P00AtanH0 q11EdgeS003G039082P00AtanP6 q11EdgeS003G039082P00AtanSeries
    q11EdgeS003G039082P00AtanDown_exact q11EdgeS003G039082P00AtanUp_exact q11EdgeS003G039082P00AtanH0_exact q11EdgeS003G039082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P00AtanDown = N3.frac (8020850303) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G039082P00AtanUp = N3.frac (16041700607) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082P00AtanH0 = N3.frac (8737168987896765354347782389903309556258367371774268445753470464794890201634316812456924208698793758436494610940742621637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d00fe58d4dca6b34
  have hBridge7 : q11EdgeS003G039082P00AtanP6 = N3.frac (70899787189132947020874256344415775573559636326771971510891171642070872299053523174872704182034467298375270584428720641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_65e2cae6c454fdb8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (8020850303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8020850303 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G039082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8020850303 : Int) * (8737168987896765354347782389903309556258367371774268445753470464794890201634316812456924208698793758436494610940742621637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (70079524523933973725140312749434024595017721480180954710725062640851645906630341100393114713789755153089866606421922571802145806011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanH0) = N3.frac (70079524523933973725140312749434024595017721480180954710725062640851645906630341100393114713789755153089866606421922571802145806011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8020850303 : Int) * (70899787189132947020874256344415775573559636326771971510891171642070872299053523174872704182034467298375270584428720641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (568676579558592516419662226325006945867165807820158774705038821865329163627337757970395251324900524186616880474822091035267204223 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanP6) = N3.frac (568676579558592516419662226325006945867165807820158774705038821865329163627337757970395251324900524186616880474822091035267204223) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (568676579558592516419662226325006945867165807820158774705038821865329163627337757970395251324900524186616880474822091035267204223 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (568676579558592516419662226325006945867165807820158774705038821865329163627337757970395251324900524186616880474822091035267204223 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanP6) / (13 : Rat)) = N3.frac (568676579558592516419662226325006945867165807820158774705038821865329163627337757970395251324900524186616880474822091035267204223) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((70079524523933973725140312749434024595017721480180954710725062640851645906630341100393114713789755153089866606421922571802145806011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (568676579558592516419662226325006945867165807820158774705038821865329163627337757970395251324900524186616880474822091035267204223 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (275343076525726249980991632734521703567409632466742338280689448847670024740650800387564989387576771405398122361180575568819760273079037987267248964401145097 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanH0) - ((q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanP6) / (13 : Rat))) = N3.frac (275343076525726249980991632734521703567409632466742338280689448847670024740650800387564989387576771405398122361180575568819760273079037987267248964401145097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((70079524523933973725140312749434024595017721480180954710725062640851645906630341100393114713789755153089866606421922571802145806011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (568676579558592516419662226325006945867165807820158774705038821865329163627337757970395251324900524186616880474822091035267204223 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (275343076525726249980995573663218044613548420725970770578824308306718218440959506306600516118680708856060857200272257129452373528060728504358123366126410487 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanH0) + ((q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanP6) / (13 : Rat))) = N3.frac (275343076525726249980995573663218044613548420725970770578824308306718218440959506306600516118680708856060857200272257129452373528060728504358123366126410487) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16041700607 : Int) * 549755813888 - (8020850303 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G039082P00AtanUp - q11EdgeS003G039082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((275343076525726249980995573663218044613548420725970770578824308306718218440959506306600516118680708856060857200272257129452373528060728504358123366126410487 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (275343076542891675206701612489217073814724345560253681142342817277720504237630022660987276660467719160320500247256437318949902987084831783712803640982592247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanH0) + ((q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P00AtanUp - q11EdgeS003G039082P00AtanDown)) = N3.frac (275343076542891675206701612489217073814724345560253681142342817277720504237630022660987276660467719160320500247256437318949902987084831783712803640982592247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G039082P00AtanSeries.lo = N3.frac (275343076525726249980991632734521703567409632466742338280689448847670024740650800387564989387576771405398122361180575568819760273079037987267248964401145097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_447248a264f56bc3
  have hBridge52 : q11EdgeS003G039082P00AtanSeries.hi = N3.frac (275343076542891675206701612489217073814724345560253681142342817277720504237630022660987276660467719160320500247256437318949902987084831783712803640982592247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb268dfd28d387a4
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (275343076525726249980991632734521703567409632466742338280689448847670024740650800387564989387576771405398122361180575568819760273079037987267248964401145097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (275343076525726249980991632734521703567409632466742338280689448847670024740650800387564989387576771405398122361180575568819760273079037987267248964401145097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanH0) - ((q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanP6) / (13 : Rat))) = q11EdgeS003G039082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (275343076542891675206701612489217073814724345560253681142342817277720504237630022660987276660467719160320500247256437318949902987084831783712803640982592247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (275343076542891675206701612489217073814724345560253681142342817277720504237630022660987276660467719160320500247256437318949902987084831783712803640982592247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanH0) + ((q11EdgeS003G039082P00AtanDown * q11EdgeS003G039082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P00AtanUp - q11EdgeS003G039082P00AtanDown)) = q11EdgeS003G039082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ba52678d3e50f5ab : q11EdgeS003G039082P00AtanShifted.lo = N3.frac (467202053826687452145431526194521141041795532934053827660841673235626651327442874495093407718731712189395325111121289571735948627344302734497755260810630490238589021658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b79136ac1bb189dc : q11EdgeS003G039082P00AtanShifted.hi = N3.frac (467202053828324474665826533234302891543829644943700504586255054861454154720444582177745901774365960968506224523384575404751269932596037974145598016584695076658869381161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P00AtanShifted_exact : atanS q11EdgeS003G039082P00AtanReduced = q11EdgeS003G039082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082P00AtanReduced q11EdgeS003G039082P00AtanRatio q11EdgeS003G039082P00AtanIndex q11EdgeS003G039082P00AtanSeries q11EdgeS003G039082P00AtanShifted
    q11EdgeS003G039082P00AtanIndex_exact q11EdgeS003G039082P00AtanRatio_exact q11EdgeS003G039082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G039082P00AtanSeries.lo = N3.frac (275343076525726249980991632734521703567409632466742338280689448847670024740650800387564989387576771405398122361180575568819760273079037987267248964401145097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_447248a264f56bc3
  have hBridge9 : q11EdgeS003G039082P00AtanSeries.hi = N3.frac (275343076542891675206701612489217073814724345560253681142342817277720504237630022660987276660467719160320500247256437318949902987084831783712803640982592247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb268dfd28d387a4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (275343076525726249980991632734521703567409632466742338280689448847670024740650800387564989387576771405398122361180575568819760273079037987267248964401145097 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (467202053826687452145431526194521141041795532934053827660841673235626651327442874495093407718731712189395325111121289571735948627344302734497755260810630490238589021658297 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G039082P00AtanSeries.lo) = N3.frac (467202053826687452145431526194521141041795532934053827660841673235626651327442874495093407718731712189395325111121289571735948627344302734497755260810630490238589021658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (275343076542891675206701612489217073814724345560253681142342817277720504237630022660987276660467719160320500247256437318949902987084831783712803640982592247 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (467202053828324474665826533234302891543829644943700504586255054861454154720444582177745901774365960968506224523384575404751269932596037974145598016584695076658869381161799 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G039082P00AtanSeries.hi) = N3.frac (467202053828324474665826533234302891543829644943700504586255054861454154720444582177745901774365960968506224523384575404751269932596037974145598016584695076658869381161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G039082P00AtanShifted.lo = N3.frac (467202053826687452145431526194521141041795532934053827660841673235626651327442874495093407718731712189395325111121289571735948627344302734497755260810630490238589021658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba52678d3e50f5ab
  have hBridge21 : q11EdgeS003G039082P00AtanShifted.hi = N3.frac (467202053828324474665826533234302891543829644943700504586255054861454154720444582177745901774365960968506224523384575404751269932596037974145598016584695076658869381161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b79136ac1bb189dc
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (467202053826687452145431526194521141041795532934053827660841673235626651327442874495093407718731712189395325111121289571735948627344302734497755260810630490238589021658297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (467202053826687452145431526194521141041795532934053827660841673235626651327442874495093407718731712189395325111121289571735948627344302734497755260810630490238589021658297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G039082P00AtanSeries.lo) = q11EdgeS003G039082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (467202053828324474665826533234302891543829644943700504586255054861454154720444582177745901774365960968506224523384575404751269932596037974145598016584695076658869381161799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (467202053828324474665826533234302891543829644943700504586255054861454154720444582177745901774365960968506224523384575404751269932596037974145598016584695076658869381161799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G039082P00AtanSeries.hi) = q11EdgeS003G039082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G039082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8bbab3ae4eeb1a9f : q11EdgeS003G039082P00AtanPositive.lo = N3.frac (2360113983581404154481264363721922506030564009100724124062155873687449306483742631275453066450717944242269755212681476158997413595203290078479374148773574472106379609578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d23d3ae33b87d50 : q11EdgeS003G039082P00AtanPositive.hi = N3.frac (2360113983583041177010658997222439224216603500132196924267085773926802801908133185373870352184760918932313082683344441725829976763646306043140045964673945670470457791669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P00AtanPositive_exact : atanP q11EdgeS003G039082P00AtanMagnitude = q11EdgeS003G039082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082P00AtanMagnitude q11EdgeS003G039082P00AtanReduced q11EdgeS003G039082P00AtanShifted q11EdgeS003G039082P00AtanPositive
    q11EdgeS003G039082P00AtanReduced_exact q11EdgeS003G039082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P00AtanMagnitude = N3.frac (10659694523907790355991) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (1 : Int) * 2830772015650000000000 < (10659694523907790355991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7828922508257790355990 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082P00AtanShifted.lo = N3.frac (467202053826687452145431526194521141041795532934053827660841673235626651327442874495093407718731712189395325111121289571735948627344302734497755260810630490238589021658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba52678d3e50f5ab
  have hBridge24 : q11EdgeS003G039082P00AtanShifted.hi = N3.frac (467202053828324474665826533234302891543829644943700504586255054861454154720444582177745901774365960968506224523384575404751269932596037974145598016584695076658869381161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b79136ac1bb189dc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (467202053828324474665826533234302891543829644943700504586255054861454154720444582177745901774365960968506224523384575404751269932596037974145598016584695076658869381161799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2360113983581404154481264363721922506030564009100724124062155873687449306483742631275453066450717944242269755212681476158997413595203290078479374148773574472106379609578681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P00AtanShifted.hi) = N3.frac (2360113983581404154481264363721922506030564009100724124062155873687449306483742631275453066450717944242269755212681476158997413595203290078479374148773574472106379609578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (467202053826687452145431526194521141041795532934053827660841673235626651327442874495093407718731712189395325111121289571735948627344302734497755260810630490238589021658297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2360113983583041177010658997222439224216603500132196924267085773926802801908133185373870352184760918932313082683344441725829976763646306043140045964673945670470457791669063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P00AtanShifted.lo) = N3.frac (2360113983583041177010658997222439224216603500132196924267085773926802801908133185373870352184760918932313082683344441725829976763646306043140045964673945670470457791669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082P00AtanPositive.lo = N3.frac (2360113983581404154481264363721922506030564009100724124062155873687449306483742631275453066450717944242269755212681476158997413595203290078479374148773574472106379609578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8bbab3ae4eeb1a9f
  have hBridge46 : q11EdgeS003G039082P00AtanPositive.hi = N3.frac (2360113983583041177010658997222439224216603500132196924267085773926802801908133185373870352184760918932313082683344441725829976763646306043140045964673945670470457791669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d23d3ae33b87d50
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2360113983581404154481264363721922506030564009100724124062155873687449306483742631275453066450717944242269755212681476158997413595203290078479374148773574472106379609578681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2360113983581404154481264363721922506030564009100724124062155873687449306483742631275453066450717944242269755212681476158997413595203290078479374148773574472106379609578681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P00AtanShifted.hi) = q11EdgeS003G039082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2360113983583041177010658997222439224216603500132196924267085773926802801908133185373870352184760918932313082683344441725829976763646306043140045964673945670470457791669063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2360113983583041177010658997222439224216603500132196924267085773926802801908133185373870352184760918932313082683344441725829976763646306043140045964673945670470457791669063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P00AtanShifted.lo) = q11EdgeS003G039082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082P00AtanValue_exact : atanI q11EdgeS003G039082P00AtanArgument = q11EdgeS003G039082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082P00AtanArgument q11EdgeS003G039082P00AtanMagnitude q11EdgeS003G039082P00AtanPositive q11EdgeS003G039082P00AtanValue
    q11EdgeS003G039082P00AtanMagnitude_exact q11EdgeS003G039082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P00AtanArgument = N3.frac (10659694523907790355991) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (0 : Int) * 2830772015650000000000 ≤ (10659694523907790355991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10659694523907790355991 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P00AtanPositive.lo = N3.frac (2360113983581404154481264363721922506030564009100724124062155873687449306483742631275453066450717944242269755212681476158997413595203290078479374148773574472106379609578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8bbab3ae4eeb1a9f
  have hBridge10 : q11EdgeS003G039082P00AtanPositive.hi = N3.frac (2360113983583041177010658997222439224216603500132196924267085773926802801908133185373870352184760918932313082683344441725829976763646306043140045964673945670470457791669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d23d3ae33b87d50
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1441711374992 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2360113983581404154481264363721922506030564009100724124062155873687449306483742631275453066450717944242269755212681476158997413595203290078479374148773574472106379609578681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 370068377007794354261502010462530196993775407002976180933091245205429070069051949814952930851959975083413496639296187325372480604821731522479426018653351962030907857043456 rfl
  have hInt13 : (2360113983581404154481264363721922506030564009100724124062155873687449306483742631275453066450717944242269755212681476158997413595203290078479374148773574472106379609578681 : Int) * 1099511627776 < ((1441711374992 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1429856915139199182539573793902694458909528315702222225344678037947529265612693232371532680827975971680034875998959957677193331420439590866280138498722648037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G039082P00AtanPositive.lo) = N3.frac (1441711374992) 1099511627776 := root129_rdn_cert (1441711374992 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1441711374994 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2360113983583041177010658997222439224216603500132196924267085773926802801908133185373870352184760918932313082683344441725829976763646306043140045964673945670470457791669063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 370068390861479105492503955931048323723683484289078766800175729999496803896684710361761438158732075556019280268550088099931227382370568924062796857192742237953751030693887 rfl
  have hInt17 : (2360113983583041177010658997222439224216603500132196924267085773926802801908133185373870352184760918932313082683344441725829976763646306043140045964673945670470457791669063 : Int) * 1099511627776 ≤ (1441711374994 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1429856901285514431308571848434176332179620238416119639477593553153461531785060471824724173521203871207429092369706056902634584642890753464696767660183257762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G039082P00AtanPositive.hi) = N3.frac (1441711374994) 1099511627776 := root129_rup_cert (1441711374994 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082P00AtanValue.lo = N3.frac (90106960937) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G039082P00AtanValue.hi = N3.frac (720855687497) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1441711374992 : Int) * 68719476736 = (90106960937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082P00AtanPositive.lo) = q11EdgeS003G039082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1441711374994 : Int) * 549755813888 = (720855687497 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082P00AtanPositive.hi) = q11EdgeS003G039082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082P00 : EV := ⟨⟨((176693703789 : Rat) / 1099511627776), ((176693703793 : Rat) / 1099511627776)⟩, ⟨((804598094389 : Rat) / 1099511627776), ((402299047195 : Rat) / 549755813888)⟩, ⟨((90106960937 : Rat) / 68719476736), ((720855687497 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G039082P00AtU_exact : edge q11EdgeS003G039082P00U q11EdgeS003G039082Y = q11EdgeS003G039082P00 := by
  refine q11Edge082_exact q11EdgeS003G039082P00U q11EdgeS003G039082Y q11EdgeS003G039082P00LogArgument q11EdgeS003G039082P00AtanArgument q11EdgeS003G039082P00LogValue q11EdgeS003G039082P00AtanValue q11EdgeS003G039082P00
    q11EdgeS003G039082P00LogArgument_exact q11EdgeS003G039082P00AtanArgument_exact q11EdgeS003G039082P00LogValue_exact q11EdgeS003G039082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P00U = N3.frac (10659694523907790355991) (5305610884788130045000) := rfl
  have hBridge5 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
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
  have hInt17 : 0 < (5305610884788130045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5305610884788130044999 rfl
  have hInt18 : (0 : Int) * 5305610884788130045000 ≤ (10659694523907790355991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10659694523907790355991 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082P00LogValue.lo = N3.frac (804598094389) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G039082P00LogValue.hi = N3.frac (402299047195) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (804598094389 : Int) * (1099511627776 : Int) = (804598094389 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P00LogValue.lo) = N3.frac (804598094389) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (402299047195 : Int) * (549755813888 : Int) = (402299047195 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P00LogValue.hi) = N3.frac (402299047195) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082P00AtanValue.lo = N3.frac (90106960937) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G039082P00AtanValue.hi = N3.frac (720855687497) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((804598094389 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-294913533387 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P00LogValue.lo) - (1 : Rat)) = N3.frac (-294913533387) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10659694523907790355991 : Int) * (-294913533387 : Int) * (5833580860279460462661122129920000 : Int) = (-3143688176871701200860948393971517 : Int) * 5305610884788130045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P00LogValue.lo) - (1 : Rat))) = N3.frac (-3143688176871701200860948393971517) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (569685630886666060806750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (90106960937 : Int) * (569685630886666060806750208 : Int) = (398550411618323910412578125 : Int) * 1061122176957626009 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082P00AtanValue.lo) = N3.frac (398550411618323910412578125) (569685630886666060806750208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (569685630886666060806750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3143688176871701200860948393971517 : Int) * 569685630886666060806750208 + (398550411618323910412578125 : Int) * 5833580860279460462661122129920000) * (5833580860279460462661122129920000 : Int) = (937468038099935641763851606028483 : Int) * 5833580860279460462661122129920000 * 569685630886666060806750208 := rfl
  have hBridge57 : ((q11EdgeS003G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P00AtanValue.lo)) = N3.frac (937468038099935641763851606028483) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((402299047195 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-147456766693 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P00LogValue.hi) - (1 : Rat)) = N3.frac (-147456766693) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2916790430139730231330561064960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10659694523907790355991 : Int) * (-147456766693 : Int) * (2916790430139730231330561064960000 : Int) = (-1571844088430520753168520301807763 : Int) * 5305610884788130045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1571844088430520753168520301807763) (2916790430139730231330561064960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (720855687497 : Int) * (4557485047093328486454001664 : Int) = (3188403292951014364575078125 : Int) * 1061122176957626009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082P00AtanValue.hi) = N3.frac (3188403292951014364575078125) (4557485047093328486454001664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2916790430139730231330561064960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2916790430139730231330561064960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1571844088430520753168520301807763 : Int) * 4557485047093328486454001664 + (3188403292951014364575078125 : Int) * 2916790430139730231330561064960000) * (2916790430139730231330561064960000 : Int) = (468734019058128440159529698192237 : Int) * 2916790430139730231330561064960000 * 4557485047093328486454001664 := rfl
  have hBridge77 : ((q11EdgeS003G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P00AtanValue.hi)) = N3.frac (468734019058128440159529698192237) (2916790430139730231330561064960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5833580860279460462661122129920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (176693703789 : Int) * 5833580860279460462661122129920000 ≤ (937468038099935641763851606028483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3834640886430478829251943683063808 rfl
  have hInt80 : (937468038099935641763851606028483 : Int) * 1099511627776 < ((176693703789 : Int)+1) * 5833580860279460462661122129920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1998939973848981633409178446856191 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P00AtanValue.lo))) = N3.frac (176693703789) 1099511627776 := root129_rdn_cert (176693703789 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2916790430139730231330561064960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((176693703793 : Int)-1) * 2916790430139730231330561064960000 < (468734019058128440159529698192237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139644938374512728750198108454911 rfl
  have hInt84 : (468734019058128440159529698192237 : Int) * 1099511627776 ≤ (176693703793 : Int) * 2916790430139730231330561064960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 777145491765217502580362956505088 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P00AtanValue.hi))) = N3.frac (176693703793) 1099511627776 := root129_rup_cert (176693703793 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082P00.g.lo = N3.frac (176693703789) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (176693703789 : Int) * 1099511627776 = (176693703789 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P00AtanValue.lo))) = q11EdgeS003G039082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082P00.g.hi = N3.frac (176693703793) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (176693703793 : Int) * 1099511627776 = (176693703793 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P00AtanValue.hi))) = q11EdgeS003G039082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082P00.l.lo = N3.frac (804598094389) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (804598094389 : Int) * 1099511627776 = (804598094389 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P00LogValue.lo) = q11EdgeS003G039082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082P00.l.hi = N3.frac (402299047195) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (402299047195 : Int) * 549755813888 = (402299047195 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P00LogValue.hi) = q11EdgeS003G039082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082P00.a.lo = N3.frac (90106960937) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (90106960937 : Int) * 68719476736 = (90106960937 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G039082P00AtanValue.lo = q11EdgeS003G039082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082P00.a.hi = N3.frac (720855687497) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (720855687497 : Int) * 549755813888 = (720855687497 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G039082P00AtanValue.hi = q11EdgeS003G039082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082P00_exact : edge (q11EdgeS003G039082X - pinnedEdge 0) q11EdgeS003G039082Y = q11EdgeS003G039082P00 := by
  rw [q11EdgeS003G039082P00U_exact]
  exact q11EdgeS003G039082P00AtU_exact

end Li2Lean.P0.Q11Data
end
