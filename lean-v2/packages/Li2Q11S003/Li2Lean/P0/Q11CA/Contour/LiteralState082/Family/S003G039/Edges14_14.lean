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
def q11EdgeS003G039082E0U : Rat := ((11986097245104822867241 : Rat) / 5305610884788130045000)
def q11EdgeS003G039082E0LogArgument : Rat := ((151679797373696588030434189535586624310952081 : Rat) / 28149506860782284146139968527831702025000000)
def q11EdgeS003G039082E0AtanArgument : Rat := ((11986097245104822867241 : Rat) / 2830772015650000000000)
theorem q11EdgeS003G039082E0U_exact : q11EdgeS003G039082X = q11EdgeS003G039082E0U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : q11EdgeS003G039082E0U = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11986097245104822867241 : Int) * 5305610884788130045000 = (11986097245104822867241 : Int) * 5305610884788130045000 := rfl
  have hBridge6 : q11EdgeS003G039082X = q11EdgeS003G039082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G039082E0LogArgument_exact : q11EdgeS003G039082E0U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082E0LogArgument := by
  have hBridge1 : q11EdgeS003G039082E0U = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hInt2 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11986097245104822867241 : Int) * (11986097245104822867241 : Int) * (28149506860782284146139968527831702025000000 : Int) = (143666527169109424185511689535586624310952081 : Int) * 5305610884788130045000 * 5305610884788130045000 := rfl
  have hBridge6 : (q11EdgeS003G039082E0U * q11EdgeS003G039082E0U) = N3.frac (143666527169109424185511689535586624310952081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0U ^ 2) = (q11EdgeS003G039082E0U * q11EdgeS003G039082E0U) := pow_two q11EdgeS003G039082E0U
  have hBridge8 : (q11EdgeS003G039082E0U ^ 2) = N3.frac (143666527169109424185511689535586624310952081) (28149506860782284146139968527831702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((143666527169109424185511689535586624310952081 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 28149506860782284146139968527831702025000000) * (28149506860782284146139968527831702025000000 : Int) = (151679797373696588030434189535586624310952081 : Int) * 28149506860782284146139968527831702025000000 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082E0U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (151679797373696588030434189535586624310952081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082E0LogArgument = N3.frac (151679797373696588030434189535586624310952081) (28149506860782284146139968527831702025000000) := rfl
  have hInt23 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151679797373696588030434189535586624310952081 : Int) * 28149506860782284146139968527831702025000000 = (151679797373696588030434189535586624310952081 : Int) * 28149506860782284146139968527831702025000000 := rfl
  have hBridge26 : ((q11EdgeS003G039082E0U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082E0AtanArgument_exact : q11EdgeS003G039082E0U / q11EdgeS003G039082Y = q11EdgeS003G039082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G039082E0U = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11986097245104822867241 : Int) * 1061122176957626009 * (2830772015650000000000 : Int) = (11986097245104822867241 : Int) * 5305610884788130045000 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082E0U / q11EdgeS003G039082Y) = N3.frac (11986097245104822867241) (2830772015650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082E0AtanArgument = N3.frac (11986097245104822867241) (2830772015650000000000) := rfl
  have hInt10 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11986097245104822867241 : Int) * 2830772015650000000000 = (11986097245104822867241 : Int) * 2830772015650000000000 := rfl
  have hBridge13 : (q11EdgeS003G039082E0U / q11EdgeS003G039082Y) = q11EdgeS003G039082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082E0LogK : Int := 3
def q11EdgeS003G039082E0LogDown : Rat := ((740571148083 : Rat) / 1099511627776)
def q11EdgeS003G039082E0LogUp : Rat := ((185142787021 : Rat) / 274877906944)
def q11EdgeS003G039082E0LogY : Rat := ((-358940479693 : Rat) / 1840082775859)
theorem q11EdgeS003G039082E0LogK_exact : logRed q11EdgeS003G039082E0LogArgument = q11EdgeS003G039082E0LogK := by
  have hBridge1 : q11EdgeS003G039082E0LogArgument = N3.frac (151679797373696588030434189535586624310952081) (28149506860782284146139968527831702025000000) := rfl
  have hInt2 : (28149506860782284146139968527831702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1736087094100860435884731149852037965622321 : Int) * 151679797373696588030434189535586624310952081 + (-9354669691325108429895624368110758841835887 : Int) * 28149506860782284146139968527831702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082E0LogArgument.num = (151679797373696588030434189535586624310952081 : Int) ∧ q11EdgeS003G039082E0LogArgument.den = (28149506860782284146139968527831702025000000 : Nat) := N3.canonical hInt2 (1736087094100860435884731149852037965622321) (-9354669691325108429895624368110758841835887) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 151679797373696588030434189535586624310952081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (151679797373696588030434189535586624310952081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 151679797373696588030434189535586624310952081 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (151679797373696588030434189535586624310952081 : Int) * 1 * (112598027443129136584559874111326808100000000 : Int) = (151679797373696588030434189535586624310952081 : Int) * 28149506860782284146139968527831702025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082E0LogArgument / pow2z (2 : Int)) = N3.frac (151679797373696588030434189535586624310952081) (112598027443129136584559874111326808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (112598027443129136584559874111326808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112598027443129136584559874111326808099999999 rfl
  have hInt41 : (4 : Int) * 112598027443129136584559874111326808100000000 < (151679797373696588030434189535586624310952081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4647282348573217753063072161452640532856242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G039082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G039082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 151679797373696588030434189535586624310952081 : Int) - (Nat.log2 28149506860782284146139968527831702025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G039082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G039082E0LogDown_exact : rdn (q11EdgeS003G039082E0LogArgument / pow2z q11EdgeS003G039082E0LogK) = q11EdgeS003G039082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G039082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G039082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E0LogArgument = N3.frac (151679797373696588030434189535586624310952081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225196054886258273169119748222653616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151679797373696588030434189535586624310952081 : Int) * 1 * (225196054886258273169119748222653616200000000 : Int) = (151679797373696588030434189535586624310952081 : Int) * 28149506860782284146139968527831702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082E0LogArgument / pow2z q11EdgeS003G039082E0LogK) = N3.frac (151679797373696588030434189535586624310952081) (225196054886258273169119748222653616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (225196054886258273169119748222653616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (740571148083 : Int) * 225196054886258273169119748222653616200000000 ≤ (151679797373696588030434189535586624310952081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208413930767926800557667517122249220044601856 rfl
  have hInt18 : (151679797373696588030434189535586624310952081 : Int) * 1099511627776 < ((740571148083 : Int)+1) * 225196054886258273169119748222653616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16782124118331472611452231100404396155398143 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082E0LogArgument / pow2z q11EdgeS003G039082E0LogK)) = N3.frac (740571148083) 1099511627776 := root129_rdn_cert (740571148083 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082E0LogDown = N3.frac (740571148083) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (740571148083 : Int) * 1099511627776 = (740571148083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082E0LogArgument / pow2z q11EdgeS003G039082E0LogK)) = q11EdgeS003G039082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082E0LogUp_exact : rup (q11EdgeS003G039082E0LogArgument / pow2z q11EdgeS003G039082E0LogK) = q11EdgeS003G039082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G039082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G039082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E0LogArgument = N3.frac (151679797373696588030434189535586624310952081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225196054886258273169119748222653616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151679797373696588030434189535586624310952081 : Int) * 1 * (225196054886258273169119748222653616200000000 : Int) = (151679797373696588030434189535586624310952081 : Int) * 28149506860782284146139968527831702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082E0LogArgument / pow2z q11EdgeS003G039082E0LogK) = N3.frac (151679797373696588030434189535586624310952081) (225196054886258273169119748222653616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (225196054886258273169119748222653616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((740571148084 : Int)-1) * 225196054886258273169119748222653616200000000 < (151679797373696588030434189535586624310952081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208413930767926800557667517122249220044601855 rfl
  have hInt18 : (151679797373696588030434189535586624310952081 : Int) * 1099511627776 ≤ (740571148084 : Int) * 225196054886258273169119748222653616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16782124118331472611452231100404396155398144 rfl
  have hBridge19 : (rup (q11EdgeS003G039082E0LogArgument / pow2z q11EdgeS003G039082E0LogK)) = N3.frac (740571148084) 1099511627776 := root129_rup_cert (740571148084 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082E0LogUp = N3.frac (185142787021) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (740571148084 : Int) * 274877906944 = (185142787021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082E0LogArgument / pow2z q11EdgeS003G039082E0LogK)) = q11EdgeS003G039082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082E0LogY_exact : logCoordinate q11EdgeS003G039082E0LogDown = q11EdgeS003G039082E0LogY := by
  have hBridge1 : q11EdgeS003G039082E0LogDown = N3.frac (740571148083) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740571148083 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-358940479693 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082E0LogDown - (1 : Rat)) = N3.frac (-358940479693) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((740571148083 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1840082775859 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082E0LogDown + (1 : Rat)) = N3.frac (1840082775859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-358940479693 : Int) * 1099511627776 * (1840082775859 : Int) = (-358940479693 : Int) * 1099511627776 * (1840082775859 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082E0LogDown - (1 : Rat)) / (q11EdgeS003G039082E0LogDown + (1 : Rat))) = N3.frac (-358940479693) (1840082775859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082E0LogDown = ((q11EdgeS003G039082E0LogDown - (1 : Rat)) / (q11EdgeS003G039082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082E0LogDown = N3.frac (-358940479693) (1840082775859) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hInt23 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-358940479693 : Int) * 1840082775859 = (-358940479693 : Int) * 1840082775859 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082E0LogDown = q11EdgeS003G039082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082E0LogH0 : Rat := ((1561990343541711854205855190426383498164437991448999152055269631558878969801355477384509514945695757383500462694264852232319948 : Rat) / 1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465)
def q11EdgeS003G039082E0LogH1 : Rat := ((155366042028600209696567894837932360481037062008118992677242593304518380406471298025040255051713139267 : Rat) / 455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265)
def q11EdgeS003G039082E0LogH2 : Rat := ((27653767184939592202904055465539772098408784791939982803625505696018237883488 : Rat) / 134501584222073544744702980715169577947314879311313713488745703887388351784065)
def q11EdgeS003G039082E0LogH3 : Rat := ((1169606441380754080793898849207106215660814110808415 : Rat) / 7944794625792540089303931371674041034558708372221573)
def q11EdgeS003G039082E0LogH4 : Rat := ((38404495253802759673434932 : Rat) / 335204557579283320485600219)
def q11EdgeS003G039082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082E0LogP1 : Rat := ((128838267962240945374249 : Rat) / 3385904622012962833187881)
def q11EdgeS003G039082E0LogP2 : Rat := ((16599299291510201602827452127694447990672314001 : Rat) / 11464350109368744717610290579616220829089045270161)
def q11EdgeS003G039082E0LogP3 : Rat := ((2138624970105027630141789260151219031591390537904074342720093787560249 : Rat) / 38817196023686448699769980004377944573539647708892846605698615840516118841)
def q11EdgeS003G039082E0LogP4 : Rat := ((275536736969131080889421885072677485199347341706576806966142081976027474567738622095940628001 : Rat) / 131431323430183148968193390718655281823779286255384583101522368050044726567840209827076045476965921)
def q11EdgeS003G039082E0LogP5 : Rat := ((35499675951070411224142409682506029330801889141540153937256196254091118762845870691279482814637916399359385033746249 : Rat) / 445013925479537740719208432421021873798729695684428991631908902999499134353270752475586632208906838568726051080872027203401)
def q11EdgeS003G039082E0LogP6 : Rat := ((4573716762756730324733341107567646473727509430058877530553427749752125463002538394335929187695108444393446750779600862945181017459804942001 : Rat) / 1506774707141299044006880789498874041523950666077655595525756885022722818649328804591221628787103962613479573513498673258546812805556461538035183281)
theorem q11EdgeS003G039082E0LogH6_exact : hsum (q11EdgeS003G039082E0LogY ^ 2) 6 0 = q11EdgeS003G039082E0LogH6 := by
  have hBridge1 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hInt2 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-358940479693 : Int) * (-358940479693 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1840082775859 * 1840082775859 := rfl
  have hBridge6 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0LogY ^ 2) = (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) := pow_two q11EdgeS003G039082E0LogY
  have hBridge8 : (q11EdgeS003G039082E0LogY ^ 2) = N3.frac (128838267962240945374249) (3385904622012962833187881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082E0LogH5_exact : hsum (q11EdgeS003G039082E0LogY ^ 2) 5 1 = q11EdgeS003G039082E0LogH5 := by
  have hBridge1 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hInt2 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-358940479693 : Int) * (-358940479693 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1840082775859 * 1840082775859 := rfl
  have hBridge6 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0LogY ^ 2) = (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) := pow_two q11EdgeS003G039082E0LogY
  have hBridge8 : (q11EdgeS003G039082E0LogY ^ 2) = N3.frac (128838267962240945374249) (3385904622012962833187881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128838267962240945374249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3385904622012962833187881 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH6)) = q11EdgeS003G039082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082E0LogY ^ 2) 5 0 q11EdgeS003G039082E0LogH6 q11EdgeS003G039082E0LogH5 q11EdgeS003G039082E0LogH6_exact hBridge32
theorem q11EdgeS003G039082E0LogH4_exact : hsum (q11EdgeS003G039082E0LogY ^ 2) 4 2 = q11EdgeS003G039082E0LogH4 := by
  have hBridge1 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hInt2 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-358940479693 : Int) * (-358940479693 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1840082775859 * 1840082775859 := rfl
  have hBridge6 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0LogY ^ 2) = (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) := pow_two q11EdgeS003G039082E0LogY
  have hBridge8 : (q11EdgeS003G039082E0LogY ^ 2) = N3.frac (128838267962240945374249) (3385904622012962833187881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E0LogH4 = N3.frac (38404495253802759673434932) (335204557579283320485600219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37244950842142591165066691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128838267962240945374249 : Int) * (1 : Int) * (37244950842142591165066691 : Int) = (128838267962240945374249 : Int) * 3385904622012962833187881 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH5) = N3.frac (128838267962240945374249) (37244950842142591165066691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37244950842142591165066691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (335204557579283320485600219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37244950842142591165066691 + (128838267962240945374249 : Int) * 9) * (335204557579283320485600219 : Int) = (38404495253802759673434932 : Int) * 9 * 37244950842142591165066691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH5)) = N3.frac (38404495253802759673434932) (335204557579283320485600219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (335204557579283320485600219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (335204557579283320485600219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38404495253802759673434932 : Int) * 335204557579283320485600219 = (38404495253802759673434932 : Int) * 335204557579283320485600219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH5)) = q11EdgeS003G039082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082E0LogY ^ 2) 4 1 q11EdgeS003G039082E0LogH5 q11EdgeS003G039082E0LogH4 q11EdgeS003G039082E0LogH5_exact hBridge32
theorem q11EdgeS003G039082E0LogH3_exact : hsum (q11EdgeS003G039082E0LogY ^ 2) 3 3 = q11EdgeS003G039082E0LogH3 := by
  have hBridge1 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hInt2 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-358940479693 : Int) * (-358940479693 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1840082775859 * 1840082775859 := rfl
  have hBridge6 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0LogY ^ 2) = (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) := pow_two q11EdgeS003G039082E0LogY
  have hBridge8 : (q11EdgeS003G039082E0LogY ^ 2) = N3.frac (128838267962240945374249) (3385904622012962833187881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E0LogH3 = N3.frac (1169606441380754080793898849207106215660814110808415) (7944794625792540089303931371674041034558708372221573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082E0LogH4 = N3.frac (38404495253802759673434932) (335204557579283320485600219) := rfl
  have hInt19 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (335204557579283320485600219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1134970660827505727043418767382005862079815481745939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128838267962240945374249 : Int) * (38404495253802759673434932 : Int) * (1134970660827505727043418767382005862079815481745939 : Int) = (4947968650464050535782868832157193368714089866068 : Int) * 3385904622012962833187881 * 335204557579283320485600219 := rfl
  have hBridge23 : ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH4) = N3.frac (4947968650464050535782868832157193368714089866068) (1134970660827505727043418767382005862079815481745939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1134970660827505727043418767382005862079815481745939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7944794625792540089303931371674041034558708372221573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1134970660827505727043418767382005862079815481745939 + (4947968650464050535782868832157193368714089866068 : Int) * 7) * (7944794625792540089303931371674041034558708372221573 : Int) = (1169606441380754080793898849207106215660814110808415 : Int) * 7 * 1134970660827505727043418767382005862079815481745939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH4)) = N3.frac (1169606441380754080793898849207106215660814110808415) (7944794625792540089303931371674041034558708372221573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7944794625792540089303931371674041034558708372221573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7944794625792540089303931371674041034558708372221573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1169606441380754080793898849207106215660814110808415 : Int) * 7944794625792540089303931371674041034558708372221573 = (1169606441380754080793898849207106215660814110808415 : Int) * 7944794625792540089303931371674041034558708372221573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH4)) = q11EdgeS003G039082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082E0LogY ^ 2) 3 2 q11EdgeS003G039082E0LogH4 q11EdgeS003G039082E0LogH3 q11EdgeS003G039082E0LogH4_exact hBridge32
theorem q11EdgeS003G039082E0LogH2_exact : hsum (q11EdgeS003G039082E0LogY ^ 2) 2 4 = q11EdgeS003G039082E0LogH2 := by
  have hBridge1 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hInt2 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-358940479693 : Int) * (-358940479693 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1840082775859 * 1840082775859 := rfl
  have hBridge6 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0LogY ^ 2) = (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) := pow_two q11EdgeS003G039082E0LogY
  have hBridge8 : (q11EdgeS003G039082E0LogY ^ 2) = N3.frac (128838267962240945374249) (3385904622012962833187881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E0LogH2 = N3.frac (27653767184939592202904055465539772098408784791939982803625505696018237883488) (134501584222073544744702980715169577947314879311313713488745703887388351784065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082E0LogH3 = N3.frac (1169606441380754080793898849207106215660814110808415) (7944794625792540089303931371674041034558708372221573) := rfl
  have hInt19 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7944794625792540089303931371674041034558708372221573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26900316844414708948940596143033915589462975862262742697749140777477670356813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128838267962240945374249 : Int) * (1169606441380754080793898849207106215660814110808415 : Int) * (26900316844414708948940596143033915589462975862262742697749140777477670356813 : Int) = (150690068104976650792691864501171301789161785935448021175272983708113505335 : Int) * 3385904622012962833187881 * 7944794625792540089303931371674041034558708372221573 := rfl
  have hBridge23 : ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH3) = N3.frac (150690068104976650792691864501171301789161785935448021175272983708113505335) (26900316844414708948940596143033915589462975862262742697749140777477670356813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26900316844414708948940596143033915589462975862262742697749140777477670356813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134501584222073544744702980715169577947314879311313713488745703887388351784065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26900316844414708948940596143033915589462975862262742697749140777477670356813 + (150690068104976650792691864501171301789161785935448021175272983708113505335 : Int) * 5) * (134501584222073544744702980715169577947314879311313713488745703887388351784065 : Int) = (27653767184939592202904055465539772098408784791939982803625505696018237883488 : Int) * 5 * 26900316844414708948940596143033915589462975862262742697749140777477670356813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH3)) = N3.frac (27653767184939592202904055465539772098408784791939982803625505696018237883488) (134501584222073544744702980715169577947314879311313713488745703887388351784065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134501584222073544744702980715169577947314879311313713488745703887388351784065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134501584222073544744702980715169577947314879311313713488745703887388351784065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27653767184939592202904055465539772098408784791939982803625505696018237883488 : Int) * 134501584222073544744702980715169577947314879311313713488745703887388351784065 = (27653767184939592202904055465539772098408784791939982803625505696018237883488 : Int) * 134501584222073544744702980715169577947314879311313713488745703887388351784065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH3)) = q11EdgeS003G039082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082E0LogY ^ 2) 2 3 q11EdgeS003G039082E0LogH3 q11EdgeS003G039082E0LogH2 q11EdgeS003G039082E0LogH3_exact hBridge32
theorem q11EdgeS003G039082E0LogH1_exact : hsum (q11EdgeS003G039082E0LogY ^ 2) 1 5 = q11EdgeS003G039082E0LogH1 := by
  have hBridge1 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hInt2 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-358940479693 : Int) * (-358940479693 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1840082775859 * 1840082775859 := rfl
  have hBridge6 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0LogY ^ 2) = (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) := pow_two q11EdgeS003G039082E0LogY
  have hBridge8 : (q11EdgeS003G039082E0LogY ^ 2) = N3.frac (128838267962240945374249) (3385904622012962833187881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E0LogH1 = N3.frac (155366042028600209696567894837932360481037062008118992677242593304518380406471298025040255051713139267) (455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082E0LogH2 = N3.frac (27653767184939592202904055465539772098408784791939982803625505696018237883488) (134501584222073544744702980715169577947314879311313713488745703887388351784065) := rfl
  have hInt19 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134501584222073544744702980715169577947314879311313713488745703887388351784065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128838267962240945374249 : Int) * (27653767184939592202904055465539772098408784791939982803625505696018237883488 : Int) * (455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265 : Int) = (3562863466738672638304528557885509974571986383149799194984258206716721220615855674767422525817500512 : Int) * 3385904622012962833187881 * 134501584222073544744702980715169577947314879311313713488745703887388351784065 := rfl
  have hBridge23 : ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH2) = N3.frac (3562863466738672638304528557885509974571986383149799194984258206716721220615855674767422525817500512) (455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265 + (3562863466738672638304528557885509974571986383149799194984258206716721220615855674767422525817500512 : Int) * 3) * (455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265 : Int) = (155366042028600209696567894837932360481037062008118992677242593304518380406471298025040255051713139267 : Int) * 3 * 455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH2)) = N3.frac (155366042028600209696567894837932360481037062008118992677242593304518380406471298025040255051713139267) (455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155366042028600209696567894837932360481037062008118992677242593304518380406471298025040255051713139267 : Int) * 455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265 = (155366042028600209696567894837932360481037062008118992677242593304518380406471298025040255051713139267 : Int) * 455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH2)) = q11EdgeS003G039082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082E0LogY ^ 2) 1 4 q11EdgeS003G039082E0LogH2 q11EdgeS003G039082E0LogH1 q11EdgeS003G039082E0LogH2_exact hBridge32
theorem q11EdgeS003G039082E0LogH0_exact : hsum (q11EdgeS003G039082E0LogY ^ 2) 0 6 = q11EdgeS003G039082E0LogH0 := by
  have hBridge1 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hInt2 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-358940479693 : Int) * (-358940479693 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1840082775859 * 1840082775859 := rfl
  have hBridge6 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0LogY ^ 2) = (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) := pow_two q11EdgeS003G039082E0LogY
  have hBridge8 : (q11EdgeS003G039082E0LogY ^ 2) = N3.frac (128838267962240945374249) (3385904622012962833187881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E0LogH0 = N3.frac (1561990343541711854205855190426383498164437991448999152055269631558878969801355477384509514945695757383500462694264852232319948) (1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082E0LogH1 = N3.frac (155366042028600209696567894837932360481037062008118992677242593304518380406471298025040255051713139267) (455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265) := rfl
  have hInt19 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128838267962240945374249 : Int) * (155366042028600209696567894837932360481037062008118992677242593304518380406471298025040255051713139267 : Int) * (1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465 : Int) = (20017091755113582613797972087542705451839595902452696050705282665614469267272320056601834341833561742864695699043277972535483 : Int) * 3385904622012962833187881 * 455409535685584611174790098840140551519395226874907580446775005293404977557566327050818497577686916265 := rfl
  have hBridge23 : ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH1) = N3.frac (20017091755113582613797972087542705451839595902452696050705282665614469267272320056601834341833561742864695699043277972535483) (1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465 + (20017091755113582613797972087542705451839595902452696050705282665614469267272320056601834341833561742864695699043277972535483 : Int) * 1) * (1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465 : Int) = (1561990343541711854205855190426383498164437991448999152055269631558878969801355477384509514945695757383500462694264852232319948 : Int) * 1 * 1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH1)) = N3.frac (1561990343541711854205855190426383498164437991448999152055269631558878969801355477384509514945695757383500462694264852232319948) (1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1561990343541711854205855190426383498164437991448999152055269631558878969801355477384509514945695757383500462694264852232319948 : Int) * 1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465 = (1561990343541711854205855190426383498164437991448999152055269631558878969801355477384509514945695757383500462694264852232319948 : Int) * 1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082E0LogY ^ 2) * q11EdgeS003G039082E0LogH1)) = q11EdgeS003G039082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082E0LogY ^ 2) 0 5 q11EdgeS003G039082E0LogH1 q11EdgeS003G039082E0LogH0 q11EdgeS003G039082E0LogH1_exact hBridge32
theorem q11EdgeS003G039082E0LogP0_exact : (q11EdgeS003G039082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082E0LogP0 := by
  have hBridge1 : q11EdgeS003G039082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082E0LogP1_exact : (q11EdgeS003G039082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082E0LogP1 := by
  have hBridge1 : q11EdgeS003G039082E0LogP1 = N3.frac (128838267962240945374249) (3385904622012962833187881) := rfl
  have hBridge2 : q11EdgeS003G039082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hInt4 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-358940479693 : Int) * (-358940479693 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1840082775859 * 1840082775859 := rfl
  have hBridge8 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E0LogY ^ 2) = (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) := pow_two q11EdgeS003G039082E0LogY
  have hBridge10 : (q11EdgeS003G039082E0LogY ^ 2) = N3.frac (128838267962240945374249) (3385904622012962833187881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (128838267962240945374249 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1 * 3385904622012962833187881 := rfl
  have hBridge15 : (q11EdgeS003G039082E0LogP0 * (q11EdgeS003G039082E0LogY ^ 2)) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128838267962240945374249 : Int) * 3385904622012962833187881 = (128838267962240945374249 : Int) * 3385904622012962833187881 := rfl
  have hBridge19 : (q11EdgeS003G039082E0LogP0 * (q11EdgeS003G039082E0LogY ^ 2)) = q11EdgeS003G039082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E0LogY ^ 2) 0 q11EdgeS003G039082E0LogP0 q11EdgeS003G039082E0LogP1 q11EdgeS003G039082E0LogP0_exact hBridge19
theorem q11EdgeS003G039082E0LogP2_exact : (q11EdgeS003G039082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082E0LogP2 := by
  have hBridge1 : q11EdgeS003G039082E0LogP2 = N3.frac (16599299291510201602827452127694447990672314001) (11464350109368744717610290579616220829089045270161) := rfl
  have hBridge2 : q11EdgeS003G039082E0LogP1 = N3.frac (128838267962240945374249) (3385904622012962833187881) := rfl
  have hBridge3 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hInt4 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-358940479693 : Int) * (-358940479693 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1840082775859 * 1840082775859 := rfl
  have hBridge8 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E0LogY ^ 2) = (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) := pow_two q11EdgeS003G039082E0LogY
  have hBridge10 : (q11EdgeS003G039082E0LogY ^ 2) = N3.frac (128838267962240945374249) (3385904622012962833187881) := hBridge9.trans hBridge8
  have hInt11 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11464350109368744717610290579616220829089045270161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (128838267962240945374249 : Int) * (128838267962240945374249 : Int) * (11464350109368744717610290579616220829089045270161 : Int) = (16599299291510201602827452127694447990672314001 : Int) * 3385904622012962833187881 * 3385904622012962833187881 := rfl
  have hBridge15 : (q11EdgeS003G039082E0LogP1 * (q11EdgeS003G039082E0LogY ^ 2)) = N3.frac (16599299291510201602827452127694447990672314001) (11464350109368744717610290579616220829089045270161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11464350109368744717610290579616220829089045270161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11464350109368744717610290579616220829089045270161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16599299291510201602827452127694447990672314001 : Int) * 11464350109368744717610290579616220829089045270161 = (16599299291510201602827452127694447990672314001 : Int) * 11464350109368744717610290579616220829089045270161 := rfl
  have hBridge19 : (q11EdgeS003G039082E0LogP1 * (q11EdgeS003G039082E0LogY ^ 2)) = q11EdgeS003G039082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E0LogY ^ 2) 1 q11EdgeS003G039082E0LogP1 q11EdgeS003G039082E0LogP2 q11EdgeS003G039082E0LogP1_exact hBridge19
theorem q11EdgeS003G039082E0LogP3_exact : (q11EdgeS003G039082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082E0LogP3 := by
  have hBridge1 : q11EdgeS003G039082E0LogP3 = N3.frac (2138624970105027630141789260151219031591390537904074342720093787560249) (38817196023686448699769980004377944573539647708892846605698615840516118841) := rfl
  have hBridge2 : q11EdgeS003G039082E0LogP2 = N3.frac (16599299291510201602827452127694447990672314001) (11464350109368744717610290579616220829089045270161) := rfl
  have hBridge3 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hInt4 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-358940479693 : Int) * (-358940479693 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1840082775859 * 1840082775859 := rfl
  have hBridge8 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E0LogY ^ 2) = (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) := pow_two q11EdgeS003G039082E0LogY
  have hBridge10 : (q11EdgeS003G039082E0LogY ^ 2) = N3.frac (128838267962240945374249) (3385904622012962833187881) := hBridge9.trans hBridge8
  have hInt11 : (11464350109368744717610290579616220829089045270161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38817196023686448699769980004377944573539647708892846605698615840516118841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16599299291510201602827452127694447990672314001 : Int) * (128838267962240945374249 : Int) * (38817196023686448699769980004377944573539647708892846605698615840516118841 : Int) = (2138624970105027630141789260151219031591390537904074342720093787560249 : Int) * 11464350109368744717610290579616220829089045270161 * 3385904622012962833187881 := rfl
  have hBridge15 : (q11EdgeS003G039082E0LogP2 * (q11EdgeS003G039082E0LogY ^ 2)) = N3.frac (2138624970105027630141789260151219031591390537904074342720093787560249) (38817196023686448699769980004377944573539647708892846605698615840516118841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38817196023686448699769980004377944573539647708892846605698615840516118841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38817196023686448699769980004377944573539647708892846605698615840516118841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2138624970105027630141789260151219031591390537904074342720093787560249 : Int) * 38817196023686448699769980004377944573539647708892846605698615840516118841 = (2138624970105027630141789260151219031591390537904074342720093787560249 : Int) * 38817196023686448699769980004377944573539647708892846605698615840516118841 := rfl
  have hBridge19 : (q11EdgeS003G039082E0LogP2 * (q11EdgeS003G039082E0LogY ^ 2)) = q11EdgeS003G039082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E0LogY ^ 2) 2 q11EdgeS003G039082E0LogP2 q11EdgeS003G039082E0LogP3 q11EdgeS003G039082E0LogP2_exact hBridge19
theorem q11EdgeS003G039082E0LogP4_exact : (q11EdgeS003G039082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082E0LogP4 := by
  have hBridge1 : q11EdgeS003G039082E0LogP4 = N3.frac (275536736969131080889421885072677485199347341706576806966142081976027474567738622095940628001) (131431323430183148968193390718655281823779286255384583101522368050044726567840209827076045476965921) := rfl
  have hBridge2 : q11EdgeS003G039082E0LogP3 = N3.frac (2138624970105027630141789260151219031591390537904074342720093787560249) (38817196023686448699769980004377944573539647708892846605698615840516118841) := rfl
  have hBridge3 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hInt4 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-358940479693 : Int) * (-358940479693 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1840082775859 * 1840082775859 := rfl
  have hBridge8 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E0LogY ^ 2) = (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) := pow_two q11EdgeS003G039082E0LogY
  have hBridge10 : (q11EdgeS003G039082E0LogY ^ 2) = N3.frac (128838267962240945374249) (3385904622012962833187881) := hBridge9.trans hBridge8
  have hInt11 : (38817196023686448699769980004377944573539647708892846605698615840516118841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131431323430183148968193390718655281823779286255384583101522368050044726567840209827076045476965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2138624970105027630141789260151219031591390537904074342720093787560249 : Int) * (128838267962240945374249 : Int) * (131431323430183148968193390718655281823779286255384583101522368050044726567840209827076045476965921 : Int) = (275536736969131080889421885072677485199347341706576806966142081976027474567738622095940628001 : Int) * 38817196023686448699769980004377944573539647708892846605698615840516118841 * 3385904622012962833187881 := rfl
  have hBridge15 : (q11EdgeS003G039082E0LogP3 * (q11EdgeS003G039082E0LogY ^ 2)) = N3.frac (275536736969131080889421885072677485199347341706576806966142081976027474567738622095940628001) (131431323430183148968193390718655281823779286255384583101522368050044726567840209827076045476965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131431323430183148968193390718655281823779286255384583101522368050044726567840209827076045476965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131431323430183148968193390718655281823779286255384583101522368050044726567840209827076045476965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (275536736969131080889421885072677485199347341706576806966142081976027474567738622095940628001 : Int) * 131431323430183148968193390718655281823779286255384583101522368050044726567840209827076045476965921 = (275536736969131080889421885072677485199347341706576806966142081976027474567738622095940628001 : Int) * 131431323430183148968193390718655281823779286255384583101522368050044726567840209827076045476965921 := rfl
  have hBridge19 : (q11EdgeS003G039082E0LogP3 * (q11EdgeS003G039082E0LogY ^ 2)) = q11EdgeS003G039082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E0LogY ^ 2) 3 q11EdgeS003G039082E0LogP3 q11EdgeS003G039082E0LogP4 q11EdgeS003G039082E0LogP3_exact hBridge19
theorem q11EdgeS003G039082E0LogP5_exact : (q11EdgeS003G039082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082E0LogP5 := by
  have hBridge1 : q11EdgeS003G039082E0LogP5 = N3.frac (35499675951070411224142409682506029330801889141540153937256196254091118762845870691279482814637916399359385033746249) (445013925479537740719208432421021873798729695684428991631908902999499134353270752475586632208906838568726051080872027203401) := rfl
  have hBridge2 : q11EdgeS003G039082E0LogP4 = N3.frac (275536736969131080889421885072677485199347341706576806966142081976027474567738622095940628001) (131431323430183148968193390718655281823779286255384583101522368050044726567840209827076045476965921) := rfl
  have hBridge3 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hInt4 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-358940479693 : Int) * (-358940479693 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1840082775859 * 1840082775859 := rfl
  have hBridge8 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E0LogY ^ 2) = (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) := pow_two q11EdgeS003G039082E0LogY
  have hBridge10 : (q11EdgeS003G039082E0LogY ^ 2) = N3.frac (128838267962240945374249) (3385904622012962833187881) := hBridge9.trans hBridge8
  have hInt11 : (131431323430183148968193390718655281823779286255384583101522368050044726567840209827076045476965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (445013925479537740719208432421021873798729695684428991631908902999499134353270752475586632208906838568726051080872027203401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (275536736969131080889421885072677485199347341706576806966142081976027474567738622095940628001 : Int) * (128838267962240945374249 : Int) * (445013925479537740719208432421021873798729695684428991631908902999499134353270752475586632208906838568726051080872027203401 : Int) = (35499675951070411224142409682506029330801889141540153937256196254091118762845870691279482814637916399359385033746249 : Int) * 131431323430183148968193390718655281823779286255384583101522368050044726567840209827076045476965921 * 3385904622012962833187881 := rfl
  have hBridge15 : (q11EdgeS003G039082E0LogP4 * (q11EdgeS003G039082E0LogY ^ 2)) = N3.frac (35499675951070411224142409682506029330801889141540153937256196254091118762845870691279482814637916399359385033746249) (445013925479537740719208432421021873798729695684428991631908902999499134353270752475586632208906838568726051080872027203401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (445013925479537740719208432421021873798729695684428991631908902999499134353270752475586632208906838568726051080872027203401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (445013925479537740719208432421021873798729695684428991631908902999499134353270752475586632208906838568726051080872027203401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35499675951070411224142409682506029330801889141540153937256196254091118762845870691279482814637916399359385033746249 : Int) * 445013925479537740719208432421021873798729695684428991631908902999499134353270752475586632208906838568726051080872027203401 = (35499675951070411224142409682506029330801889141540153937256196254091118762845870691279482814637916399359385033746249 : Int) * 445013925479537740719208432421021873798729695684428991631908902999499134353270752475586632208906838568726051080872027203401 := rfl
  have hBridge19 : (q11EdgeS003G039082E0LogP4 * (q11EdgeS003G039082E0LogY ^ 2)) = q11EdgeS003G039082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E0LogY ^ 2) 4 q11EdgeS003G039082E0LogP4 q11EdgeS003G039082E0LogP5 q11EdgeS003G039082E0LogP4_exact hBridge19
theorem q11EdgeS003G039082E0LogP6_exact : (q11EdgeS003G039082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082E0LogP6 := by
  have hBridge1 : q11EdgeS003G039082E0LogP6 = N3.frac (4573716762756730324733341107567646473727509430058877530553427749752125463002538394335929187695108444393446750779600862945181017459804942001) (1506774707141299044006880789498874041523950666077655595525756885022722818649328804591221628787103962613479573513498673258546812805556461538035183281) := rfl
  have hBridge2 : q11EdgeS003G039082E0LogP5 = N3.frac (35499675951070411224142409682506029330801889141540153937256196254091118762845870691279482814637916399359385033746249) (445013925479537740719208432421021873798729695684428991631908902999499134353270752475586632208906838568726051080872027203401) := rfl
  have hBridge3 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hInt4 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-358940479693 : Int) * (-358940479693 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1840082775859 * 1840082775859 := rfl
  have hBridge8 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E0LogY ^ 2) = (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) := pow_two q11EdgeS003G039082E0LogY
  have hBridge10 : (q11EdgeS003G039082E0LogY ^ 2) = N3.frac (128838267962240945374249) (3385904622012962833187881) := hBridge9.trans hBridge8
  have hInt11 : (445013925479537740719208432421021873798729695684428991631908902999499134353270752475586632208906838568726051080872027203401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1506774707141299044006880789498874041523950666077655595525756885022722818649328804591221628787103962613479573513498673258546812805556461538035183281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35499675951070411224142409682506029330801889141540153937256196254091118762845870691279482814637916399359385033746249 : Int) * (128838267962240945374249 : Int) * (1506774707141299044006880789498874041523950666077655595525756885022722818649328804591221628787103962613479573513498673258546812805556461538035183281 : Int) = (4573716762756730324733341107567646473727509430058877530553427749752125463002538394335929187695108444393446750779600862945181017459804942001 : Int) * 445013925479537740719208432421021873798729695684428991631908902999499134353270752475586632208906838568726051080872027203401 * 3385904622012962833187881 := rfl
  have hBridge15 : (q11EdgeS003G039082E0LogP5 * (q11EdgeS003G039082E0LogY ^ 2)) = N3.frac (4573716762756730324733341107567646473727509430058877530553427749752125463002538394335929187695108444393446750779600862945181017459804942001) (1506774707141299044006880789498874041523950666077655595525756885022722818649328804591221628787103962613479573513498673258546812805556461538035183281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1506774707141299044006880789498874041523950666077655595525756885022722818649328804591221628787103962613479573513498673258546812805556461538035183281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1506774707141299044006880789498874041523950666077655595525756885022722818649328804591221628787103962613479573513498673258546812805556461538035183281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4573716762756730324733341107567646473727509430058877530553427749752125463002538394335929187695108444393446750779600862945181017459804942001 : Int) * 1506774707141299044006880789498874041523950666077655595525756885022722818649328804591221628787103962613479573513498673258546812805556461538035183281 = (4573716762756730324733341107567646473727509430058877530553427749752125463002538394335929187695108444393446750779600862945181017459804942001 : Int) * 1506774707141299044006880789498874041523950666077655595525756885022722818649328804591221628787103962613479573513498673258546812805556461538035183281 := rfl
  have hBridge19 : (q11EdgeS003G039082E0LogP5 * (q11EdgeS003G039082E0LogY ^ 2)) = q11EdgeS003G039082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E0LogY ^ 2) 5 q11EdgeS003G039082E0LogP5 q11EdgeS003G039082E0LogP6 q11EdgeS003G039082E0LogP5_exact hBridge19
def q11EdgeS003G039082E0LogPositive : QI := ⟨((1851843514909 : Rat) / 1099511627776), ((925921758809 : Rat) / 549755813888)⟩
theorem q11EdgeS003G039082E0LogPositive_exact : logPos q11EdgeS003G039082E0LogArgument q11EdgeS003G039082E0LogK = q11EdgeS003G039082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082E0LogArgument q11EdgeS003G039082E0LogK q11EdgeS003G039082E0LogDown q11EdgeS003G039082E0LogUp q11EdgeS003G039082E0LogY q11EdgeS003G039082E0LogH0 q11EdgeS003G039082E0LogP6 q11EdgeS003G039082E0LogPositive
    q11EdgeS003G039082E0LogDown_exact q11EdgeS003G039082E0LogUp_exact q11EdgeS003G039082E0LogY_exact q11EdgeS003G039082E0LogH0_exact q11EdgeS003G039082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082E0LogDown = N3.frac (740571148083) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082E0LogUp = N3.frac (185142787021) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G039082E0LogY = N3.frac (-358940479693) (1840082775859) := rfl
  have hBridge7 : q11EdgeS003G039082E0LogH0 = N3.frac (1561990343541711854205855190426383498164437991448999152055269631558878969801355477384509514945695757383500462694264852232319948) (1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465) := rfl
  have hBridge8 : q11EdgeS003G039082E0LogP6 = N3.frac (4573716762756730324733341107567646473727509430058877530553427749752125463002538394335929187695108444393446750779600862945181017459804942001) (1506774707141299044006880789498874041523950666077655595525756885022722818649328804591221628787103962613479573513498673258546812805556461538035183281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (740571148083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740571148082 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1840082775859 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1840082775858 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-358940479693 : Int) * 1 < (0 : Int) * 1840082775859 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358940479692 rfl
  have hBridge16 : q11EdgeS003G039082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G039082E0LogY) = N3.frac (358940479693) (1840082775859) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-358940479693) (1840082775859))
  have hInt18 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2837358421447812478686004229577292206690862074077958866205777585485507096651058924175475382014041122310731590952126849952708101548245230435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-358940479693 : Int) * (1561990343541711854205855190426383498164437991448999152055269631558878969801355477384509514945695757383500462694264852232319948 : Int) * (2837358421447812478686004229577292206690862074077958866205777585485507096651058924175475382014041122310731590952126849952708101548245230435 : Int) = (-560661563186695917503034141620939954034322757644457187783468728400199388793828195974008858302130788000868602642966877260258684013372815964 : Int) * 1840082775859 * 1541973251786598271592057218338840792712598395546546456004564348893264500534083157327907680603862195640635766995221574259784465 := rfl
  have hBridge22 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogH0) = N3.frac (-560661563186695917503034141620939954034322757644457187783468728400199388793828195974008858302130788000868602642966877260258684013372815964) (2837358421447812478686004229577292206690862074077958866205777585485507096651058924175475382014041122310731590952126849952708101548245230435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2837358421447812478686004229577292206690862074077958866205777585485507096651058924175475382014041122310731590952126849952708101548245230435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2837358421447812478686004229577292206690862074077958866205777585485507096651058924175475382014041122310731590952126849952708101548245230435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-560661563186695917503034141620939954034322757644457187783468728400199388793828195974008858302130788000868602642966877260258684013372815964 : Int) * (2837358421447812478686004229577292206690862074077958866205777585485507096651058924175475382014041122310731590952126849952708101548245230435 : Int) = (-1121323126373391835006068283241879908068645515288914375566937456800398777587656391948017716604261576001737205285933754520517368026745631928 : Int) * 1 * 2837358421447812478686004229577292206690862074077958866205777585485507096651058924175475382014041122310731590952126849952708101548245230435 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogH0)) = N3.frac (-1121323126373391835006068283241879908068645515288914375566937456800398777587656391948017716604261576001737205285933754520517368026745631928) (2837358421447812478686004229577292206690862074077958866205777585485507096651058924175475382014041122310731590952126849952708101548245230435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1506774707141299044006880789498874041523950666077655595525756885022722818649328804591221628787103962613479573513498673258546812805556461538035183281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2772590185710693335435404201037189603882389172268344495870018469524592906430597599859421278482453522867430049921514092296500472103745581366061548560508307213379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (358940479693 : Int) * (4573716762756730324733341107567646473727509430058877530553427749752125463002538394335929187695108444393446750779600862945181017459804942001 : Int) * (2772590185710693335435404201037189603882389172268344495870018469524592906430597599859421278482453522867430049921514092296500472103745581366061548560508307213379 : Int) = (1641692088803815859824025119460926937726792156595514534049986620261445475536450855339588416816162058060238793150482155464620023169740194228050983285693 : Int) * 1840082775859 * 1506774707141299044006880789498874041523950666077655595525756885022722818649328804591221628787103962613479573513498673258546812805556461538035183281 := rfl
  have hBridge32 : ((-q11EdgeS003G039082E0LogY) * q11EdgeS003G039082E0LogP6) = N3.frac (1641692088803815859824025119460926937726792156595514534049986620261445475536450855339588416816162058060238793150482155464620023169740194228050983285693) (2772590185710693335435404201037189603882389172268344495870018469524592906430597599859421278482453522867430049921514092296500472103745581366061548560508307213379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1840082775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-358940479693 : Int) * (-358940479693 : Int) * (3385904622012962833187881 : Int) = (128838267962240945374249 : Int) * 1840082775859 * 1840082775859 := rfl
  have hBridge37 : (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) = N3.frac (128838267962240945374249) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G039082E0LogY ^ 2) = (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogY) := pow_two q11EdgeS003G039082E0LogY
  have hBridge39 : (q11EdgeS003G039082E0LogY ^ 2) = N3.frac (128838267962240945374249) (3385904622012962833187881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3385904622012962833187881 - (128838267962240945374249 : Int) * 1) * (3385904622012962833187881 : Int) = (3257066354050721887813632 : Int) * 1 * 3385904622012962833187881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G039082E0LogY ^ 2)) = N3.frac (3257066354050721887813632) (3385904622012962833187881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2772590185710693335435404201037189603882389172268344495870018469524592906430597599859421278482453522867430049921514092296500472103745581366061548560508307213379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3385904622012962833187881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2667089364756172631102241395370394824390075903932802700976361663477846844674533350629482036928714141455475039034086464875180725840846446361400202509470387929088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3257066354050721887813632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1641692088803815859824025119460926937726792156595514534049986620261445475536450855339588416816162058060238793150482155464620023169740194228050983285693 : Int) * 3385904622012962833187881 * (2667089364756172631102241395370394824390075903932802700976361663477846844674533350629482036928714141455475039034086464875180725840846446361400202509470387929088 : Int) = (1641692088803815859824025119460926937726792156595514534049986620261445475536450855339588416816162058060238793150482155464620023169740194228050983285693 : Int) * 2772590185710693335435404201037189603882389172268344495870018469524592906430597599859421278482453522867430049921514092296500472103745581366061548560508307213379 * (3257066354050721887813632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G039082E0LogY) * q11EdgeS003G039082E0LogP6) / ((1 : Rat) - (q11EdgeS003G039082E0LogY ^ 2))) = N3.frac (1641692088803815859824025119460926937726792156595514534049986620261445475536450855339588416816162058060238793150482155464620023169740194228050983285693) (2667089364756172631102241395370394824390075903932802700976361663477846844674533350629482036928714141455475039034086464875180725840846446361400202509470387929088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2667089364756172631102241395370394824390075903932802700976361663477846844674533350629482036928714141455475039034086464875180725840846446361400202509470387929088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1333544682378086315551120697685197412195037951966401350488180831738923422337266675314741018464357070727737519517043232437590362920423223180700101254735193964544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1641692088803815859824025119460926937726792156595514534049986620261445475536450855339588416816162058060238793150482155464620023169740194228050983285693 : Int) * (1333544682378086315551120697685197412195037951966401350488180831738923422337266675314741018464357070727737519517043232437590362920423223180700101254735193964544 : Int) = (1641692088803815859824025119460926937726792156595514534049986620261445475536450855339588416816162058060238793150482155464620023169740194228050983285693 : Int) * 1 * 2667089364756172631102241395370394824390075903932802700976361663477846844674533350629482036928714141455475039034086464875180725840846446361400202509470387929088 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G039082E0LogY) * q11EdgeS003G039082E0LogP6) / ((1 : Rat) - (q11EdgeS003G039082E0LogY ^ 2)))) = N3.frac (1641692088803815859824025119460926937726792156595514534049986620261445475536450855339588416816162058060238793150482155464620023169740194228050983285693) (1333544682378086315551120697685197412195037951966401350488180831738923422337266675314741018464357070727737519517043232437590362920423223180700101254735193964544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G039082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G039082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G039082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G039082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((185142787021 : Int) * 1099511627776 - (740571148083 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G039082E0LogUp - q11EdgeS003G039082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (740571148083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (740571148083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (740571148083 : Int) = (1 : Int) * 1099511627776 * (740571148083 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G039082E0LogUp - q11EdgeS003G039082E0LogDown) / q11EdgeS003G039082E0LogDown) = N3.frac (1) (740571148083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2837358421447812478686004229577292206690862074077958866205777585485507096651058924175475382014041122310731590952126849952708101548245230435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1333544682378086315551120697685197412195037951966401350488180831738923422337266675314741018464357070727737519517043232437590362920423223180700101254735193964544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1121323126373391835006068283241879908068645515288914375566937456800398777587656391948017716604261576001737205285933754520517368026745631928 : Int) * 1333544682378086315551120697685197412195037951966401350488180831738923422337266675314741018464357070727737519517043232437590362920423223180700101254735193964544 - (1641692088803815859824025119460926937726792156595514534049986620261445475536450855339588416816162058060238793150482155464620023169740194228050983285693 : Int) * 2837358421447812478686004229577292206690862074077958866205777585485507096651058924175475382014041122310731590952126849952708101548245230435) * (1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320 : Int) = (-608703973051111064647628429695583192569959680740411784414026110256507729086079621766281791260735058455887348236136866465028039973307600686014014769187670717115831 : Int) * 2837358421447812478686004229577292206690862074077958866205777585485507096651058924175475382014041122310731590952126849952708101548245230435 * 1333544682378086315551120697685197412195037951966401350488180831738923422337266675314741018464357070727737519517043232437590362920423223180700101254735193964544 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082E0LogY) * q11EdgeS003G039082E0LogP6) / ((1 : Rat) - (q11EdgeS003G039082E0LogY ^ 2))))) = N3.frac (-608703973051111064647628429695583192569959680740411784414026110256507729086079621766281791260735058455887348236136866465028039973307600686014014769187670717115831) (1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G039082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (146889124693554849096445503790512372120406039669150691968331228319020896224932003973820293076165429753354724411219113680402457158383257176752912230417170432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-608703973051111064647628429695583192569959680740411784414026110256507729086079621766281791260735058455887348236136866465028039973307600686014014769187670717115831 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320) * (146889124693554849096445503790512372120406039669150691968331228319020896224932003973820293076165429753354724411219113680402457158383257176752912230417170432000000000000000000000 : Int) = (247396813369438675942167573404609802059772564956778347949328992324895712919207622973009849953633985040357791179318447708672747006706616223657950645819887295534787484555100440057 : Int) * 1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082E0LogY) * q11EdgeS003G039082E0LogP6) / ((1 : Rat) - (q11EdgeS003G039082E0LogY ^ 2))))) + ((q11EdgeS003G039082E0LogK : Rat) * L2.lo)) = N3.frac (247396813369438675942167573404609802059772564956778347949328992324895712919207622973009849953633985040357791179318447708672747006706616223657950645819887295534787484555100440057) (146889124693554849096445503790512372120406039669150691968331228319020896224932003973820293076165429753354724411219113680402457158383257176752912230417170432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2837358421447812478686004229577292206690862074077958866205777585485507096651058924175475382014041122310731590952126849952708101548245230435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1333544682378086315551120697685197412195037951966401350488180831738923422337266675314741018464357070727737519517043232437590362920423223180700101254735193964544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1121323126373391835006068283241879908068645515288914375566937456800398777587656391948017716604261576001737205285933754520517368026745631928 : Int) * 1333544682378086315551120697685197412195037951966401350488180831738923422337266675314741018464357070727737519517043232437590362920423223180700101254735193964544 + (1641692088803815859824025119460926937726792156595514534049986620261445475536450855339588416816162058060238793150482155464620023169740194228050983285693 : Int) * 2837358421447812478686004229577292206690862074077958866205777585485507096651058924175475382014041122310731590952126849952708101548245230435) * (1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320 : Int) = (-608703969258802339510813793502085166615218454591521902678387536601038636282140573277080315426285815610552994116985254287414260850035347163914166102389899327165001 : Int) * 2837358421447812478686004229577292206690862074077958866205777585485507096651058924175475382014041122310731590952126849952708101548245230435 * 1333544682378086315551120697685197412195037951966401350488180831738923422337266675314741018464357070727737519517043232437590362920423223180700101254735193964544 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082E0LogY) * q11EdgeS003G039082E0LogP6) / ((1 : Rat) - (q11EdgeS003G039082E0LogY ^ 2))))) = N3.frac (-608703969258802339510813793502085166615218454591521902678387536601038636282140573277080315426285815610552994116985254287414260850035347163914166102389899327165001) (1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (740571148083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-608703969258802339510813793502085166615218454591521902678387536601038636282140573277080315426285815610552994116985254287414260850035347163914166102389899327165001 : Int) * 740571148083 + (1 : Int) * 1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320) * (1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320 : Int) = (-608703969256722533793113776082702197404517288352465190146724763236168312342145250011016578388956303413261744925198804686053461392381522235012370222981889282789961 : Int) * 1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320 * 740571148083 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082E0LogY) * q11EdgeS003G039082E0LogP6) / ((1 : Rat) - (q11EdgeS003G039082E0LogY ^ 2))))) + ((q11EdgeS003G039082E0LogUp - q11EdgeS003G039082E0LogDown) / q11EdgeS003G039082E0LogDown)) = N3.frac (-608703969256722533793113776082702197404517288352465190146724763236168312342145250011016578388956303413261744925198804686053461392381522235012370222981889282789961) (1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G039082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (146889124693554849096445503790512372120406039669150691968331228319020896224932003973820293076165429753354724411219113680402457158383257176752912230417170432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-608703969256722533793113776082702197404517288352465190146724763236168312342145250011016578388956303413261744925198804686053461392381522235012370222981889282789961 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320) * (146889124693554849096445503790512372120406039669150691968331228319020896224932003973820293076165429753354724411219113680402457158383257176752912230417170432000000000000000000000 : Int) = (247396813731299764776847690624279245595465449936543839749690354164562365352924961376448473623275230317056016290318228270982602380666408670881413242114771777217278391351332420103 : Int) * 1540244108146689694461544405826403011085268834521193559813848860658456552799543009988525876326332416690536835042184933465416869173088822773708616949219149029048320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082E0LogY) * q11EdgeS003G039082E0LogP6) / ((1 : Rat) - (q11EdgeS003G039082E0LogY ^ 2))))) + ((q11EdgeS003G039082E0LogUp - q11EdgeS003G039082E0LogDown) / q11EdgeS003G039082E0LogDown)) + ((q11EdgeS003G039082E0LogK : Rat) * L2.hi)) = N3.frac (247396813731299764776847690624279245595465449936543839749690354164562365352924961376448473623275230317056016290318228270982602380666408670881413242114771777217278391351332420103) (146889124693554849096445503790512372120406039669150691968331228319020896224932003973820293076165429753354724411219113680402457158383257176752912230417170432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (146889124693554849096445503790512372120406039669150691968331228319020896224932003973820293076165429753354724411219113680402457158383257176752912230417170432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1851843514909 : Int) * 146889124693554849096445503790512372120406039669150691968331228319020896224932003973820293076165429753354724411219113680402457158383257176752912230417170432000000000000000000000 ≤ (247396813369438675942167573404609802059772564956778347949328992324895712919207622973009849953633985040357791179318447708672747006706616223657950645819887295534787484555100440057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7798587640114594274775731361592678781551569174774352650839914644554992757225489722915532230486245043292154748175959932684107008870527451986934245330592889410944010245984223232 rfl
  have hInt115 : (247396813369438675942167573404609802059772564956778347949328992324895712919207622973009849953633985040357791179318447708672747006706616223657950645819887295534787484555100440057 : Int) * 1099511627776 < ((1851843514909 : Int)+1) * 146889124693554849096445503790512372120406039669150691968331228319020896224932003973820293076165429753354724411219113680402457158383257176752912230417170432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139090537053440254821669772428919693338854470494376339317491313674465903467706514250904760845679184710062569663043153747718350149512729724765977985086577542589055989754015776767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082E0LogY) * q11EdgeS003G039082E0LogP6) / ((1 : Rat) - (q11EdgeS003G039082E0LogY ^ 2))))) + ((q11EdgeS003G039082E0LogK : Rat) * L2.lo))) = N3.frac (1851843514909) 1099511627776 := root129_rdn_cert (1851843514909 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (146889124693554849096445503790512372120406039669150691968331228319020896224932003973820293076165429753354724411219113680402457158383257176752912230417170432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1851843517618 : Int)-1) * 146889124693554849096445503790512372120406039669150691968331228319020896224932003973820293076165429753354724411219113680402457158383257176752912230417170432000000000000000000000 < (247396813731299764776847690624279245595465449936543839749690354164562365352924961376448473623275230317056016290318228270982602380666408670881413242114771777217278391351332420103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102523730908457885561588693231893696845492857283202283757884569357350710280396835333889950104639487484145458010929790112502718528790023676340197232230695163254269533930995580927 rfl
  have hInt119 : (247396813731299764776847690624279245595465449936543839749690354164562365352924961376448473623275230317056016290318228270982602380666408670881413242114771777217278391351332420103 : Int) * 1099511627776 ≤ (1851843517618 : Int) * 146889124693554849096445503790512372120406039669150691968331228319020896224932003973820293076165429753354724411219113680402457158383257176752912230417170432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44365393785096963534856810558618675274913182385948408210446658961670185944535168639930342971525942269209266400289323567899738629593233500412714998186475268745730466069004419072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082E0LogY) * q11EdgeS003G039082E0LogP6) / ((1 : Rat) - (q11EdgeS003G039082E0LogY ^ 2))))) + ((q11EdgeS003G039082E0LogUp - q11EdgeS003G039082E0LogDown) / q11EdgeS003G039082E0LogDown)) + ((q11EdgeS003G039082E0LogK : Rat) * L2.hi))) = N3.frac (1851843517618) 1099511627776 := root129_rup_cert (1851843517618 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G039082E0LogPositive.lo = N3.frac (1851843514909) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G039082E0LogPositive.hi = N3.frac (925921758809) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1851843514909 : Int) * 1099511627776 = (1851843514909 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082E0LogY) * q11EdgeS003G039082E0LogP6) / ((1 : Rat) - (q11EdgeS003G039082E0LogY ^ 2))))) + ((q11EdgeS003G039082E0LogK : Rat) * L2.lo))) = q11EdgeS003G039082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1851843517618 : Int) * 549755813888 = (925921758809 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G039082E0LogY * q11EdgeS003G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082E0LogY) * q11EdgeS003G039082E0LogP6) / ((1 : Rat) - (q11EdgeS003G039082E0LogY ^ 2))))) + ((q11EdgeS003G039082E0LogUp - q11EdgeS003G039082E0LogDown) / q11EdgeS003G039082E0LogDown)) + ((q11EdgeS003G039082E0LogK : Rat) * L2.hi))) = q11EdgeS003G039082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G039082E0LogValue : QI := ⟨((1851843514909 : Rat) / 1099511627776), ((925921758809 : Rat) / 549755813888)⟩
theorem q11EdgeS003G039082E0LogValue_exact : logI q11EdgeS003G039082E0LogArgument = q11EdgeS003G039082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082E0LogArgument q11EdgeS003G039082E0LogK q11EdgeS003G039082E0LogPositive q11EdgeS003G039082E0LogValue q11EdgeS003G039082E0LogK_exact q11EdgeS003G039082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082E0LogArgument = N3.frac (151679797373696588030434189535586624310952081) (28149506860782284146139968527831702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt7 : (0 : Int) * 28149506860782284146139968527831702025000000 < (151679797373696588030434189535586624310952081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151679797373696588030434189535586624310952080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082E0LogPositive.lo = N3.frac (1851843514909) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G039082E0LogPositive.hi = N3.frac (925921758809) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G039082E0LogValue.lo = N3.frac (1851843514909) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G039082E0LogValue.hi = N3.frac (925921758809) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1851843514909 : Int) * 1099511627776 = (1851843514909 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G039082E0LogPositive.lo = q11EdgeS003G039082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (925921758809 : Int) * 549755813888 = (925921758809 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G039082E0LogPositive.hi = q11EdgeS003G039082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082E0AtanMagnitude : Rat := ((11986097245104822867241 : Rat) / 2830772015650000000000)
def q11EdgeS003G039082E0AtanReduced : Rat := ((2830772015650000000000 : Rat) / 11986097245104822867241)
def q11EdgeS003G039082E0AtanRatio : Rat := ((-663009182504822867241 : Rat) / 50775160996069291468964)
def q11EdgeS003G039082E0AtanDown : Rat := ((-14357144147 : Rat) / 1099511627776)
def q11EdgeS003G039082E0AtanUp : Rat := ((-7178572073 : Rat) / 549755813888)
def q11EdgeS003G039082E0AtanIndex : Nat := 1
theorem q11EdgeS003G039082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082E0AtanArgument = q11EdgeS003G039082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082E0AtanArgument = N3.frac (11986097245104822867241) (2830772015650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (0 : Int) * 2830772015650000000000 ≤ (11986097245104822867241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11986097245104822867241 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082E0AtanMagnitude = N3.frac (11986097245104822867241) (2830772015650000000000) := rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11986097245104822867241 : Int) * 2830772015650000000000 = (11986097245104822867241 : Int) * 2830772015650000000000 := rfl
  have hBridge11 : q11EdgeS003G039082E0AtanArgument = q11EdgeS003G039082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082E0AtanMagnitude = q11EdgeS003G039082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G039082E0AtanMagnitude = N3.frac (11986097245104822867241) (2830772015650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (1 : Int) * 2830772015650000000000 < (11986097245104822867241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9155325229454822867240 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11986097245104822867241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11986097245104822867241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2830772015650000000000 * (11986097245104822867241 : Int) = (2830772015650000000000 : Int) * 1 * (11986097245104822867241 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082E0AtanMagnitude) = N3.frac (2830772015650000000000) (11986097245104822867241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082E0AtanReduced = N3.frac (2830772015650000000000) (11986097245104822867241) := rfl
  have hInt14 : (11986097245104822867241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11986097245104822867241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2830772015650000000000 : Int) * 11986097245104822867241 = (2830772015650000000000 : Int) * 11986097245104822867241 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082E0AtanMagnitude) = q11EdgeS003G039082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082E0AtanIndex_exact : atIdx q11EdgeS003G039082E0AtanReduced = q11EdgeS003G039082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G039082E0AtanReduced = N3.frac (2830772015650000000000) (11986097245104822867241) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11986097245104822867241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11986097245104822867240 rfl
  have hInt12 : (1 : Int) * 11986097245104822867241 ≤ (2830772015650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10660078880095177132759 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (11986097245104822867241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11986097245104822867240 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2830772015650000000000 : Int) * 8 < (3 : Int) * 11986097245104822867241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13312115610114468601722 rfl
  have hBridge25 : q11EdgeS003G039082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G039082E0AtanIndex]
theorem q11EdgeS003G039082E0AtanRatio_exact : (q11EdgeS003G039082E0AtanReduced - (q11EdgeS003G039082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082E0AtanReduced * ((q11EdgeS003G039082E0AtanIndex : Rat) / 4)) = q11EdgeS003G039082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G039082E0AtanReduced = N3.frac (2830772015650000000000) (11986097245104822867241) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G039082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G039082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G039082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11986097245104822867241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47944388980419291468964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2830772015650000000000 : Int) * 4 - (1 : Int) * 11986097245104822867241) * (47944388980419291468964 : Int) = (-663009182504822867241 : Int) * 11986097245104822867241 * 4 := rfl
  have hBridge16 : (q11EdgeS003G039082E0AtanReduced - ((q11EdgeS003G039082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-663009182504822867241) (47944388980419291468964) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11986097245104822867241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11986097245104822867241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2830772015650000000000 : Int) * (1 : Int) * (11986097245104822867241 : Int) = (707693003912500000000 : Int) * 11986097245104822867241 * 4 := rfl
  have hBridge22 : (q11EdgeS003G039082E0AtanReduced * ((q11EdgeS003G039082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (707693003912500000000) (11986097245104822867241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11986097245104822867241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11986097245104822867241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11986097245104822867241 + (707693003912500000000 : Int) * 1) * (11986097245104822867241 : Int) = (12693790249017322867241 : Int) * 1 * 11986097245104822867241 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082E0AtanReduced * ((q11EdgeS003G039082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12693790249017322867241) (11986097245104822867241) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47944388980419291468964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11986097245104822867241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50775160996069291468964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12693790249017322867241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-663009182504822867241 : Int) * 11986097245104822867241 * (50775160996069291468964 : Int) = (-663009182504822867241 : Int) * 47944388980419291468964 * (12693790249017322867241 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082E0AtanReduced - ((q11EdgeS003G039082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082E0AtanReduced * ((q11EdgeS003G039082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-663009182504822867241) (50775160996069291468964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082E0AtanRatio = N3.frac (-663009182504822867241) (50775160996069291468964) := rfl
  have hInt35 : (50775160996069291468964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50775160996069291468964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-663009182504822867241 : Int) * 50775160996069291468964 = (-663009182504822867241 : Int) * 50775160996069291468964 := rfl
  have hBridge38 : ((q11EdgeS003G039082E0AtanReduced - ((q11EdgeS003G039082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082E0AtanReduced * ((q11EdgeS003G039082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082E0AtanDown_exact : rdn q11EdgeS003G039082E0AtanRatio = q11EdgeS003G039082E0AtanDown := by
  have hBridge1 : q11EdgeS003G039082E0AtanRatio = N3.frac (-663009182504822867241) (50775160996069291468964) := rfl
  have hInt2 : 0 < (50775160996069291468964 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-14357144147 : Int) * 50775160996069291468964 ≤ (-663009182504822867241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21386066289374068667692 rfl
  have hInt4 : (-663009182504822867241 : Int) * 1099511627776 < ((-14357144147 : Int)+1) * 50775160996069291468964 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29389094706695222801271 rfl
  have hBridge5 : (rdn q11EdgeS003G039082E0AtanRatio) = N3.frac (-14357144147) 1099511627776 := root129_rdn_cert (-14357144147 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14357144147 : Int) * 1099511627776 = (-14357144147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082E0AtanRatio) = q11EdgeS003G039082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082E0AtanUp_exact : rup q11EdgeS003G039082E0AtanRatio = q11EdgeS003G039082E0AtanUp := by
  have hBridge1 : q11EdgeS003G039082E0AtanRatio = N3.frac (-663009182504822867241) (50775160996069291468964) := rfl
  have hInt2 : 0 < (50775160996069291468964 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-14357144146 : Int)-1) * 50775160996069291468964 < (-663009182504822867241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21386066289374068667691 rfl
  have hInt4 : (-663009182504822867241 : Int) * 1099511627776 ≤ (-14357144146 : Int) * 50775160996069291468964 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29389094706695222801272 rfl
  have hBridge5 : (rup q11EdgeS003G039082E0AtanRatio) = N3.frac (-14357144146) 1099511627776 := root129_rup_cert (-14357144146 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082E0AtanUp = N3.frac (-7178572073) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14357144146 : Int) * 549755813888 = (-7178572073 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082E0AtanRatio) = q11EdgeS003G039082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082E0AtanH0 : Rat := ((8946987349425394810098339889274247408331748903385513337064233158125594492391724025678393691272485342067119886289186869499373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G039082E0AtanH1 : Rat := ((2466812669447372959035528435040264688974558414516957477220861740496608109081717825611904517160919963 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G039082E0AtanH2 : Rat := ((1224275914039710680244089917292070407828100113460321511264750940806512579613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G039082E0AtanH3 : Rat := ((144669476914363072898400714362885419784802409382959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G039082E0AtanH4 : Rat := ((13296328867468401294549455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G039082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082E0AtanP1 : Rat := ((206127588057736357609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G039082E0AtanP2 : Rat := ((42488582558499856271030721173954332196881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G039082E0AtanP3 : Rat := ((8758069042775580268391304693727065862618417273381904010417529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G039082E0AtanP4 : Rat := ((1805279647830458192241895496999363383521779810626181481320452452464829715746128161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G039082E0AtanP5 : Rat := ((372117939577012051433051146534141759627625448587825255381321431318911000458665500129413941760641527049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G039082E0AtanP6 : Rat := ((76703773358023968840969398312958542480400881446587527632411529878772509128815991287415258007076190424329826098956910465841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G039082E0AtanH6_exact : hsum (-q11EdgeS003G039082E0AtanDown ^ 2) 6 0 = q11EdgeS003G039082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14357144147 : Int) * (-14357144147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206127588057736357609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0AtanDown ^ 2) = (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) := pow_two q11EdgeS003G039082E0AtanDown
  have hBridge8 : (q11EdgeS003G039082E0AtanDown ^ 2) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082E0AtanDown ^ 2)) = N3.frac (-206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082E0AtanH5_exact : hsum (-q11EdgeS003G039082E0AtanDown ^ 2) 5 1 = q11EdgeS003G039082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14357144147 : Int) * (-14357144147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206127588057736357609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0AtanDown ^ 2) = (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) := pow_two q11EdgeS003G039082E0AtanDown
  have hBridge8 : (q11EdgeS003G039082E0AtanDown ^ 2) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082E0AtanDown ^ 2)) = N3.frac (-206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-206127588057736357609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH6)) = q11EdgeS003G039082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082E0AtanDown ^ 2) 5 0 q11EdgeS003G039082E0AtanH6 q11EdgeS003G039082E0AtanH5 q11EdgeS003G039082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7ad5807f8624018e : q11EdgeS003G039082E0AtanH4 = N3.frac (13296328867468401294549455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E0AtanH4_exact : hsum (-q11EdgeS003G039082E0AtanDown ^ 2) 4 2 = q11EdgeS003G039082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14357144147 : Int) * (-14357144147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206127588057736357609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0AtanDown ^ 2) = (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) := pow_two q11EdgeS003G039082E0AtanDown
  have hBridge8 : (q11EdgeS003G039082E0AtanDown ^ 2) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082E0AtanDown ^ 2)) = N3.frac (-206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082E0AtanH4 = N3.frac (13296328867468401294549455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ad5807f8624018e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-206127588057736357609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-206127588057736357609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH5) = N3.frac (-206127588057736357609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-206127588057736357609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296328867468401294549455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH5)) = N3.frac (13296328867468401294549455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296328867468401294549455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296328867468401294549455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH5)) = q11EdgeS003G039082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082E0AtanDown ^ 2) 4 1 q11EdgeS003G039082E0AtanH5 q11EdgeS003G039082E0AtanH4 q11EdgeS003G039082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3114dcde2660fabf : q11EdgeS003G039082E0AtanH3 = N3.frac (144669476914363072898400714362885419784802409382959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E0AtanH3_exact : hsum (-q11EdgeS003G039082E0AtanDown ^ 2) 3 3 = q11EdgeS003G039082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14357144147 : Int) * (-14357144147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206127588057736357609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0AtanDown ^ 2) = (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) := pow_two q11EdgeS003G039082E0AtanDown
  have hBridge8 : (q11EdgeS003G039082E0AtanDown ^ 2) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082E0AtanDown ^ 2)) = N3.frac (-206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082E0AtanH3 = N3.frac (144669476914363072898400714362885419784802409382959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3114dcde2660fabf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082E0AtanH4 = N3.frac (13296328867468401294549455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ad5807f8624018e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-206127588057736357609 : Int) * (13296328867468401294549455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2740740199473714823440582289514165876416053095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH4) = N3.frac (-2740740199473714823440582289514165876416053095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2740740199473714823440582289514165876416053095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144669476914363072898400714362885419784802409382959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH4)) = N3.frac (144669476914363072898400714362885419784802409382959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144669476914363072898400714362885419784802409382959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144669476914363072898400714362885419784802409382959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH4)) = q11EdgeS003G039082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082E0AtanDown ^ 2) 3 2 q11EdgeS003G039082E0AtanH4 q11EdgeS003G039082E0AtanH3 q11EdgeS003G039082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_85691903854033b4 : q11EdgeS003G039082E0AtanH2 = N3.frac (1224275914039710680244089917292070407828100113460321511264750940806512579613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E0AtanH2_exact : hsum (-q11EdgeS003G039082E0AtanDown ^ 2) 2 4 = q11EdgeS003G039082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14357144147 : Int) * (-14357144147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206127588057736357609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0AtanDown ^ 2) = (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) := pow_two q11EdgeS003G039082E0AtanDown
  have hBridge8 : (q11EdgeS003G039082E0AtanDown ^ 2) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082E0AtanDown ^ 2)) = N3.frac (-206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082E0AtanH2 = N3.frac (1224275914039710680244089917292070407828100113460321511264750940806512579613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85691903854033b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082E0AtanH3 = N3.frac (144669476914363072898400714362885419784802409382959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3114dcde2660fabf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-206127588057736357609 : Int) * (144669476914363072898400714362885419784802409382959 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-29820370341932031427050144554424728069245414896485342704431337854585031 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH3) = N3.frac (-29820370341932031427050144554424728069245414896485342704431337854585031) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-29820370341932031427050144554424728069245414896485342704431337854585031 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224275914039710680244089917292070407828100113460321511264750940806512579613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH3)) = N3.frac (1224275914039710680244089917292070407828100113460321511264750940806512579613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224275914039710680244089917292070407828100113460321511264750940806512579613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224275914039710680244089917292070407828100113460321511264750940806512579613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH3)) = q11EdgeS003G039082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082E0AtanDown ^ 2) 2 3 q11EdgeS003G039082E0AtanH3 q11EdgeS003G039082E0AtanH2 q11EdgeS003G039082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fd93e1a72462171c : q11EdgeS003G039082E0AtanH1 = N3.frac (2466812669447372959035528435040264688974558414516957477220861740496608109081717825611904517160919963) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E0AtanH1_exact : hsum (-q11EdgeS003G039082E0AtanDown ^ 2) 1 5 = q11EdgeS003G039082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14357144147 : Int) * (-14357144147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206127588057736357609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0AtanDown ^ 2) = (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) := pow_two q11EdgeS003G039082E0AtanDown
  have hBridge8 : (q11EdgeS003G039082E0AtanDown ^ 2) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082E0AtanDown ^ 2)) = N3.frac (-206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082E0AtanH1 = N3.frac (2466812669447372959035528435040264688974558414516957477220861740496608109081717825611904517160919963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fd93e1a72462171c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082E0AtanH2 = N3.frac (1224275914039710680244089917292070407828100113460321511264750940806512579613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85691903854033b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-206127588057736357609 : Int) * (1224275914039710680244089917292070407828100113460321511264750940806512579613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-252357041278186130721635585568003391565308804976472067971316538055674194922009664616693250825317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH2) = N3.frac (-252357041278186130721635585568003391565308804976472067971316538055674194922009664616693250825317) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-252357041278186130721635585568003391565308804976472067971316538055674194922009664616693250825317 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466812669447372959035528435040264688974558414516957477220861740496608109081717825611904517160919963 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH2)) = N3.frac (2466812669447372959035528435040264688974558414516957477220861740496608109081717825611904517160919963) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466812669447372959035528435040264688974558414516957477220861740496608109081717825611904517160919963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466812669447372959035528435040264688974558414516957477220861740496608109081717825611904517160919963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH2)) = q11EdgeS003G039082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082E0AtanDown ^ 2) 1 4 q11EdgeS003G039082E0AtanH2 q11EdgeS003G039082E0AtanH1 q11EdgeS003G039082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_406fdb9ffb35bc48 : q11EdgeS003G039082E0AtanH0 = N3.frac (8946987349425394810098339889274247408331748903385513337064233158125594492391724025678393691272485342067119886289186869499373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E0AtanH0_exact : hsum (-q11EdgeS003G039082E0AtanDown ^ 2) 0 6 = q11EdgeS003G039082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14357144147 : Int) * (-14357144147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206127588057736357609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E0AtanDown ^ 2) = (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) := pow_two q11EdgeS003G039082E0AtanDown
  have hBridge8 : (q11EdgeS003G039082E0AtanDown ^ 2) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082E0AtanDown ^ 2)) = N3.frac (-206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082E0AtanH0 = N3.frac (8946987349425394810098339889274247408331748903385513337064233158125594492391724025678393691272485342067119886289186869499373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_406fdb9ffb35bc48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082E0AtanH1 = N3.frac (2466812669447372959035528435040264688974558414516957477220861740496608109081717825611904517160919963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fd93e1a72462171c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-206127588057736357609 : Int) * (2466812669447372959035528435040264688974558414516957477220861740496608109081717825611904517160919963 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-508478145743453059420041716188736220681668767746134894001512287749517896630713713327457843192243858284604596383195048467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH1) = N3.frac (-508478145743453059420041716188736220681668767746134894001512287749517896630713713327457843192243858284604596383195048467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-508478145743453059420041716188736220681668767746134894001512287749517896630713713327457843192243858284604596383195048467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946987349425394810098339889274247408331748903385513337064233158125594492391724025678393691272485342067119886289186869499373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH1)) = N3.frac (8946987349425394810098339889274247408331748903385513337064233158125594492391724025678393691272485342067119886289186869499373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946987349425394810098339889274247408331748903385513337064233158125594492391724025678393691272485342067119886289186869499373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946987349425394810098339889274247408331748903385513337064233158125594492391724025678393691272485342067119886289186869499373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082E0AtanDown ^ 2)) * q11EdgeS003G039082E0AtanH1)) = q11EdgeS003G039082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082E0AtanDown ^ 2) 0 5 q11EdgeS003G039082E0AtanH1 q11EdgeS003G039082E0AtanH0 q11EdgeS003G039082E0AtanH1_exact hBridge33
theorem q11EdgeS003G039082E0AtanP0_exact : (q11EdgeS003G039082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G039082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6adcefc717f99ee9 : q11EdgeS003G039082E0AtanP1 = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E0AtanP1_exact : (q11EdgeS003G039082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G039082E0AtanP1 = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6adcefc717f99ee9
  have hBridge2 : q11EdgeS003G039082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14357144147 : Int) * (-14357144147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206127588057736357609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E0AtanDown ^ 2) = (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) := pow_two q11EdgeS003G039082E0AtanDown
  have hBridge10 : (q11EdgeS003G039082E0AtanDown ^ 2) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (206127588057736357609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206127588057736357609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082E0AtanP0 * (q11EdgeS003G039082E0AtanDown ^ 2)) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (206127588057736357609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (206127588057736357609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082E0AtanP0 * (q11EdgeS003G039082E0AtanDown ^ 2)) = q11EdgeS003G039082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E0AtanDown ^ 2) 0 q11EdgeS003G039082E0AtanP0 q11EdgeS003G039082E0AtanP1 q11EdgeS003G039082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_23bfaa6d40e915b5 : q11EdgeS003G039082E0AtanP2 = N3.frac (42488582558499856271030721173954332196881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E0AtanP2_exact : (q11EdgeS003G039082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G039082E0AtanP2 = N3.frac (42488582558499856271030721173954332196881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23bfaa6d40e915b5
  have hBridge2 : q11EdgeS003G039082E0AtanP1 = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6adcefc717f99ee9
  have hBridge3 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14357144147 : Int) * (-14357144147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206127588057736357609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E0AtanDown ^ 2) = (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) := pow_two q11EdgeS003G039082E0AtanDown
  have hBridge10 : (q11EdgeS003G039082E0AtanDown ^ 2) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (206127588057736357609 : Int) * (206127588057736357609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (42488582558499856271030721173954332196881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082E0AtanP1 * (q11EdgeS003G039082E0AtanDown ^ 2)) = N3.frac (42488582558499856271030721173954332196881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42488582558499856271030721173954332196881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (42488582558499856271030721173954332196881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082E0AtanP1 * (q11EdgeS003G039082E0AtanDown ^ 2)) = q11EdgeS003G039082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E0AtanDown ^ 2) 1 q11EdgeS003G039082E0AtanP1 q11EdgeS003G039082E0AtanP2 q11EdgeS003G039082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b7f551e85c59c01a : q11EdgeS003G039082E0AtanP3 = N3.frac (8758069042775580268391304693727065862618417273381904010417529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E0AtanP3_exact : (q11EdgeS003G039082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G039082E0AtanP3 = N3.frac (8758069042775580268391304693727065862618417273381904010417529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7f551e85c59c01a
  have hBridge2 : q11EdgeS003G039082E0AtanP2 = N3.frac (42488582558499856271030721173954332196881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23bfaa6d40e915b5
  have hBridge3 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14357144147 : Int) * (-14357144147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206127588057736357609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E0AtanDown ^ 2) = (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) := pow_two q11EdgeS003G039082E0AtanDown
  have hBridge10 : (q11EdgeS003G039082E0AtanDown ^ 2) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42488582558499856271030721173954332196881 : Int) * (206127588057736357609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8758069042775580268391304693727065862618417273381904010417529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082E0AtanP2 * (q11EdgeS003G039082E0AtanDown ^ 2)) = N3.frac (8758069042775580268391304693727065862618417273381904010417529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8758069042775580268391304693727065862618417273381904010417529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8758069042775580268391304693727065862618417273381904010417529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082E0AtanP2 * (q11EdgeS003G039082E0AtanDown ^ 2)) = q11EdgeS003G039082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E0AtanDown ^ 2) 2 q11EdgeS003G039082E0AtanP2 q11EdgeS003G039082E0AtanP3 q11EdgeS003G039082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_577501c50451d83b : q11EdgeS003G039082E0AtanP4 = N3.frac (1805279647830458192241895496999363383521779810626181481320452452464829715746128161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E0AtanP4_exact : (q11EdgeS003G039082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G039082E0AtanP4 = N3.frac (1805279647830458192241895496999363383521779810626181481320452452464829715746128161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_577501c50451d83b
  have hBridge2 : q11EdgeS003G039082E0AtanP3 = N3.frac (8758069042775580268391304693727065862618417273381904010417529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7f551e85c59c01a
  have hBridge3 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14357144147 : Int) * (-14357144147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206127588057736357609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E0AtanDown ^ 2) = (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) := pow_two q11EdgeS003G039082E0AtanDown
  have hBridge10 : (q11EdgeS003G039082E0AtanDown ^ 2) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8758069042775580268391304693727065862618417273381904010417529 : Int) * (206127588057736357609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1805279647830458192241895496999363383521779810626181481320452452464829715746128161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082E0AtanP3 * (q11EdgeS003G039082E0AtanDown ^ 2)) = N3.frac (1805279647830458192241895496999363383521779810626181481320452452464829715746128161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1805279647830458192241895496999363383521779810626181481320452452464829715746128161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1805279647830458192241895496999363383521779810626181481320452452464829715746128161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082E0AtanP3 * (q11EdgeS003G039082E0AtanDown ^ 2)) = q11EdgeS003G039082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E0AtanDown ^ 2) 3 q11EdgeS003G039082E0AtanP3 q11EdgeS003G039082E0AtanP4 q11EdgeS003G039082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_036bea2b43d2b0d4 : q11EdgeS003G039082E0AtanP5 = N3.frac (372117939577012051433051146534141759627625448587825255381321431318911000458665500129413941760641527049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E0AtanP5_exact : (q11EdgeS003G039082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G039082E0AtanP5 = N3.frac (372117939577012051433051146534141759627625448587825255381321431318911000458665500129413941760641527049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_036bea2b43d2b0d4
  have hBridge2 : q11EdgeS003G039082E0AtanP4 = N3.frac (1805279647830458192241895496999363383521779810626181481320452452464829715746128161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_577501c50451d83b
  have hBridge3 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14357144147 : Int) * (-14357144147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206127588057736357609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E0AtanDown ^ 2) = (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) := pow_two q11EdgeS003G039082E0AtanDown
  have hBridge10 : (q11EdgeS003G039082E0AtanDown ^ 2) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1805279647830458192241895496999363383521779810626181481320452452464829715746128161 : Int) * (206127588057736357609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (372117939577012051433051146534141759627625448587825255381321431318911000458665500129413941760641527049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082E0AtanP4 * (q11EdgeS003G039082E0AtanDown ^ 2)) = N3.frac (372117939577012051433051146534141759627625448587825255381321431318911000458665500129413941760641527049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (372117939577012051433051146534141759627625448587825255381321431318911000458665500129413941760641527049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (372117939577012051433051146534141759627625448587825255381321431318911000458665500129413941760641527049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082E0AtanP4 * (q11EdgeS003G039082E0AtanDown ^ 2)) = q11EdgeS003G039082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E0AtanDown ^ 2) 4 q11EdgeS003G039082E0AtanP4 q11EdgeS003G039082E0AtanP5 q11EdgeS003G039082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f0802c47b3ee6d18 : q11EdgeS003G039082E0AtanP6 = N3.frac (76703773358023968840969398312958542480400881446587527632411529878772509128815991287415258007076190424329826098956910465841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E0AtanP6_exact : (q11EdgeS003G039082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G039082E0AtanP6 = N3.frac (76703773358023968840969398312958542480400881446587527632411529878772509128815991287415258007076190424329826098956910465841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f0802c47b3ee6d18
  have hBridge2 : q11EdgeS003G039082E0AtanP5 = N3.frac (372117939577012051433051146534141759627625448587825255381321431318911000458665500129413941760641527049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_036bea2b43d2b0d4
  have hBridge3 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14357144147 : Int) * (-14357144147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206127588057736357609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E0AtanDown ^ 2) = (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanDown) := pow_two q11EdgeS003G039082E0AtanDown
  have hBridge10 : (q11EdgeS003G039082E0AtanDown ^ 2) = N3.frac (206127588057736357609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (372117939577012051433051146534141759627625448587825255381321431318911000458665500129413941760641527049 : Int) * (206127588057736357609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (76703773358023968840969398312958542480400881446587527632411529878772509128815991287415258007076190424329826098956910465841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082E0AtanP5 * (q11EdgeS003G039082E0AtanDown ^ 2)) = N3.frac (76703773358023968840969398312958542480400881446587527632411529878772509128815991287415258007076190424329826098956910465841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76703773358023968840969398312958542480400881446587527632411529878772509128815991287415258007076190424329826098956910465841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (76703773358023968840969398312958542480400881446587527632411529878772509128815991287415258007076190424329826098956910465841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082E0AtanP5 * (q11EdgeS003G039082E0AtanDown ^ 2)) = q11EdgeS003G039082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E0AtanDown ^ 2) 5 q11EdgeS003G039082E0AtanP5 q11EdgeS003G039082E0AtanP6 q11EdgeS003G039082E0AtanP5_exact hBridge19
def q11EdgeS003G039082E0AtanSeries : QI := ⟨((-2018774867786284249396668793259395408880847306631140937214107097856442063680294931977781731459524626238269045994692926935869623126874220516318553983282819893883 : Rat) / (45045 * 2 ^ 520)), ((-2018774867645665085947677291554195472284081195707891724497185359227036826044912848818356987364166983663646069983222377137039161088393189474189207196215861310853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G039082E0AtanShifted : QI := ⟨((3419682072211079739601413399470912504062389053880152522824210001449789474867967260030790314466512667793222343728407467842425709415021870787030481253835217243747400446332972149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3419682072224490228088486946100416064243828056147786968986321612980509272937115866300477732144535534942812232780327955268018396486355783282873558602211891400276578789569254283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G039082E0AtanPositive : QI := ⟨((19741690906236006701884481681764982392685604757784139588901460713692107881247585786308128215555351816543864593217525139142210818973376312124230213376403052743208340942576757877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19741690906249417190445280168360826808134415824998573636969371645704832606037871822415760806662898966355812932923855802947234351387973196319378386385334430664781111048444760971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G039082E0AtanValue : QI := ⟨((368027066439 : Rat) / 274877906944), ((736054132879 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a67eea80024b1c23 : q11EdgeS003G039082E0AtanSeries.lo = N3.frac (-2018774867786284249396668793259395408880847306631140937214107097856442063680294931977781731459524626238269045994692926935869623126874220516318553983282819893883) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89c33af699c74d58 : q11EdgeS003G039082E0AtanSeries.hi = N3.frac (-2018774867645665085947677291554195472284081195707891724497185359227036826044912848818356987364166983663646069983222377137039161088393189474189207196215861310853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E0AtanSeries_exact : atser q11EdgeS003G039082E0AtanRatio = q11EdgeS003G039082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082E0AtanRatio q11EdgeS003G039082E0AtanDown q11EdgeS003G039082E0AtanUp q11EdgeS003G039082E0AtanH0 q11EdgeS003G039082E0AtanP6 q11EdgeS003G039082E0AtanSeries
    q11EdgeS003G039082E0AtanDown_exact q11EdgeS003G039082E0AtanUp_exact q11EdgeS003G039082E0AtanH0_exact q11EdgeS003G039082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082E0AtanDown = N3.frac (-14357144147) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082E0AtanUp = N3.frac (-7178572073) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G039082E0AtanH0 = N3.frac (8946987349425394810098339889274247408331748903385513337064233158125594492391724025678393691272485342067119886289186869499373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_406fdb9ffb35bc48
  have hBridge7 : q11EdgeS003G039082E0AtanP6 = N3.frac (76703773358023968840969398312958542480400881446587527632411529878772509128815991287415258007076190424329826098956910465841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f0802c47b3ee6d18
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-14357144147 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14357144146 rfl
  have hBridge11 : q11EdgeS003G039082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-14357144147 : Int) * (8946987349425394810098339889274247408331748903385513337064233158125594492391724025678393691272485342067119886289186869499373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-128453187057085850910967557035710389256360087802514991291822193249226204457337276626507827689014487911002243156584104812822175887119831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanH0) = N3.frac (-128453187057085850910967557035710389256360087802514991291822193249226204457337276626507827689014487911002243156584104812822175887119831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G039082E0AtanDown) = N3.frac (14357144147) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14357144147) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14357144147 : Int) * (76703773358023968840969398312958542480400881446587527632411529878772509128815991287415258007076190424329826098956910465841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1101247130719968359730834170795004412426138377274515015470877963694334348983284578352116966254788811933724409174167049899852156582627 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G039082E0AtanDown) * q11EdgeS003G039082E0AtanP6) = N3.frac (1101247130719968359730834170795004412426138377274515015470877963694334348983284578352116966254788811933724409174167049899852156582627) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1101247130719968359730834170795004412426138377274515015470877963694334348983284578352116966254788811933724409174167049899852156582627 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1101247130719968359730834170795004412426138377274515015470877963694334348983284578352116966254788811933724409174167049899852156582627 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G039082E0AtanDown) * q11EdgeS003G039082E0AtanP6) / (13 : Rat)) = N3.frac (1101247130719968359730834170795004412426138377274515015470877963694334348983284578352116966254788811933724409174167049899852156582627) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-128453187057085850910967557035710389256360087802514991291822193249226204457337276626507827689014487911002243156584104812822175887119831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1101247130719968359730834170795004412426138377274515015470877963694334348983284578352116966254788811933724409174167049899852156582627 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2018774867786284249396668793259395408880847306631140937214107097856442063680294931977781731459524626238269045994692926935869623126874220516318553983282819893883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanH0) - (((-q11EdgeS003G039082E0AtanDown) * q11EdgeS003G039082E0AtanP6) / (13 : Rat))) = N3.frac (-2018774867786284249396668793259395408880847306631140937214107097856442063680294931977781731459524626238269045994692926935869623126874220516318553983282819893883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-128453187057085850910967557035710389256360087802514991291822193249226204457337276626507827689014487911002243156584104812822175887119831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1101247130719968359730834170795004412426138377274515015470877963694334348983284578352116966254788811933724409174167049899852156582627 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2018774867786284249396661161616779519500114371950337327833528984717487551291237718793493329722486172076141065824116781249402922416718643538662748007837702288773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanH0) + (((-q11EdgeS003G039082E0AtanDown) * q11EdgeS003G039082E0AtanP6) / (13 : Rat))) = N3.frac (-2018774867786284249396661161616779519500114371950337327833528984717487551291237718793493329722486172076141065824116781249402922416718643538662748007837702288773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7178572073 : Int) * 1099511627776 - (-14357144147 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G039082E0AtanUp - q11EdgeS003G039082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2018774867786284249396661161616779519500114371950337327833528984717487551291237718793493329722486172076141065824116781249402922416718643538662748007837702288773 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2018774867645665085947677291554195472284081195707891724497185359227036826044912848818356987364166983663646069983222377137039161088393189474189207196215861310853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanH0) + (((-q11EdgeS003G039082E0AtanDown) * q11EdgeS003G039082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G039082E0AtanUp - q11EdgeS003G039082E0AtanDown)) = N3.frac (-2018774867645665085947677291554195472284081195707891724497185359227036826044912848818356987364166983663646069983222377137039161088393189474189207196215861310853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G039082E0AtanSeries.lo = N3.frac (-2018774867786284249396668793259395408880847306631140937214107097856442063680294931977781731459524626238269045994692926935869623126874220516318553983282819893883) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a67eea80024b1c23
  have hBridge53 : q11EdgeS003G039082E0AtanSeries.hi = N3.frac (-2018774867645665085947677291554195472284081195707891724497185359227036826044912848818356987364166983663646069983222377137039161088393189474189207196215861310853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89c33af699c74d58
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2018774867786284249396668793259395408880847306631140937214107097856442063680294931977781731459524626238269045994692926935869623126874220516318553983282819893883 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-2018774867786284249396668793259395408880847306631140937214107097856442063680294931977781731459524626238269045994692926935869623126874220516318553983282819893883 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanH0) - (((-q11EdgeS003G039082E0AtanDown) * q11EdgeS003G039082E0AtanP6) / (13 : Rat))) = q11EdgeS003G039082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2018774867645665085947677291554195472284081195707891724497185359227036826044912848818356987364166983663646069983222377137039161088393189474189207196215861310853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-2018774867645665085947677291554195472284081195707891724497185359227036826044912848818356987364166983663646069983222377137039161088393189474189207196215861310853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G039082E0AtanDown * q11EdgeS003G039082E0AtanH0) + (((-q11EdgeS003G039082E0AtanDown) * q11EdgeS003G039082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G039082E0AtanUp - q11EdgeS003G039082E0AtanDown)) = q11EdgeS003G039082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b3baf2d63168b7bc : q11EdgeS003G039082E0AtanShifted.lo = N3.frac (3419682072211079739601413399470912504062389053880152522824210001449789474867967260030790314466512667793222343728407467842425709415021870787030481253835217243747400446332972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_675e35513964f8e8 : q11EdgeS003G039082E0AtanShifted.hi = N3.frac (3419682072224490228088486946100416064243828056147786968986321612980509272937115866300477732144535534942812232780327955268018396486355783282873558602211891400276578789569254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E0AtanShifted_exact : atanS q11EdgeS003G039082E0AtanReduced = q11EdgeS003G039082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082E0AtanReduced q11EdgeS003G039082E0AtanRatio q11EdgeS003G039082E0AtanIndex q11EdgeS003G039082E0AtanSeries q11EdgeS003G039082E0AtanShifted
    q11EdgeS003G039082E0AtanIndex_exact q11EdgeS003G039082E0AtanRatio_exact q11EdgeS003G039082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G039082E0AtanSeries.lo = N3.frac (-2018774867786284249396668793259395408880847306631140937214107097856442063680294931977781731459524626238269045994692926935869623126874220516318553983282819893883) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a67eea80024b1c23
  have hBridge9 : q11EdgeS003G039082E0AtanSeries.hi = N3.frac (-2018774867645665085947677291554195472284081195707891724497185359227036826044912848818356987364166983663646069983222377137039161088393189474189207196215861310853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89c33af699c74d58
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-2018774867786284249396668793259395408880847306631140937214107097856442063680294931977781731459524626238269045994692926935869623126874220516318553983282819893883 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3419682072211079739601413399470912504062389053880152522824210001449789474867967260030790314466512667793222343728407467842425709415021870787030481253835217243747400446332972149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G039082E0AtanSeries.lo) = N3.frac (3419682072211079739601413399470912504062389053880152522824210001449789474867967260030790314466512667793222343728407467842425709415021870787030481253835217243747400446332972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-2018774867645665085947677291554195472284081195707891724497185359227036826044912848818356987364166983663646069983222377137039161088393189474189207196215861310853 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3419682072224490228088486946100416064243828056147786968986321612980509272937115866300477732144535534942812232780327955268018396486355783282873558602211891400276578789569254283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G039082E0AtanSeries.hi) = N3.frac (3419682072224490228088486946100416064243828056147786968986321612980509272937115866300477732144535534942812232780327955268018396486355783282873558602211891400276578789569254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G039082E0AtanShifted.lo = N3.frac (3419682072211079739601413399470912504062389053880152522824210001449789474867967260030790314466512667793222343728407467842425709415021870787030481253835217243747400446332972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3baf2d63168b7bc
  have hBridge21 : q11EdgeS003G039082E0AtanShifted.hi = N3.frac (3419682072224490228088486946100416064243828056147786968986321612980509272937115866300477732144535534942812232780327955268018396486355783282873558602211891400276578789569254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_675e35513964f8e8
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3419682072211079739601413399470912504062389053880152522824210001449789474867967260030790314466512667793222343728407467842425709415021870787030481253835217243747400446332972149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3419682072211079739601413399470912504062389053880152522824210001449789474867967260030790314466512667793222343728407467842425709415021870787030481253835217243747400446332972149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G039082E0AtanSeries.lo) = q11EdgeS003G039082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3419682072224490228088486946100416064243828056147786968986321612980509272937115866300477732144535534942812232780327955268018396486355783282873558602211891400276578789569254283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3419682072224490228088486946100416064243828056147786968986321612980509272937115866300477732144535534942812232780327955268018396486355783282873558602211891400276578789569254283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G039082E0AtanSeries.hi) = q11EdgeS003G039082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G039082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_830052973a99f89c : q11EdgeS003G039082E0AtanPositive.lo = N3.frac (19741690906236006701884481681764982392685604757784139588901460713692107881247585786308128215555351816543864593217525139142210818973376312124230213376403052743208340942576757877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a6cb709c18c10a4 : q11EdgeS003G039082E0AtanPositive.hi = N3.frac (19741690906249417190445280168360826808134415824998573636969371645704832606037871822415760806662898966355812932923855802947234351387973196319378386385334430664781111048444760971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E0AtanPositive_exact : atanP q11EdgeS003G039082E0AtanMagnitude = q11EdgeS003G039082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082E0AtanMagnitude q11EdgeS003G039082E0AtanReduced q11EdgeS003G039082E0AtanShifted q11EdgeS003G039082E0AtanPositive
    q11EdgeS003G039082E0AtanReduced_exact q11EdgeS003G039082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082E0AtanMagnitude = N3.frac (11986097245104822867241) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (1 : Int) * 2830772015650000000000 < (11986097245104822867241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9155325229454822867240 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082E0AtanShifted.lo = N3.frac (3419682072211079739601413399470912504062389053880152522824210001449789474867967260030790314466512667793222343728407467842425709415021870787030481253835217243747400446332972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3baf2d63168b7bc
  have hBridge24 : q11EdgeS003G039082E0AtanShifted.hi = N3.frac (3419682072224490228088486946100416064243828056147786968986321612980509272937115866300477732144535534942812232780327955268018396486355783282873558602211891400276578789569254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_675e35513964f8e8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3419682072224490228088486946100416064243828056147786968986321612980509272937115866300477732144535534942812232780327955268018396486355783282873558602211891400276578789569254283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19741690906236006701884481681764982392685604757784139588901460713692107881247585786308128215555351816543864593217525139142210818973376312124230213376403052743208340942576757877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082E0AtanShifted.hi) = N3.frac (19741690906236006701884481681764982392685604757784139588901460713692107881247585786308128215555351816543864593217525139142210818973376312124230213376403052743208340942576757877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3419682072211079739601413399470912504062389053880152522824210001449789474867967260030790314466512667793222343728407467842425709415021870787030481253835217243747400446332972149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19741690906249417190445280168360826808134415824998573636969371645704832606037871822415760806662898966355812932923855802947234351387973196319378386385334430664781111048444760971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082E0AtanShifted.lo) = N3.frac (19741690906249417190445280168360826808134415824998573636969371645704832606037871822415760806662898966355812932923855802947234351387973196319378386385334430664781111048444760971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082E0AtanPositive.lo = N3.frac (19741690906236006701884481681764982392685604757784139588901460713692107881247585786308128215555351816543864593217525139142210818973376312124230213376403052743208340942576757877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_830052973a99f89c
  have hBridge46 : q11EdgeS003G039082E0AtanPositive.hi = N3.frac (19741690906249417190445280168360826808134415824998573636969371645704832606037871822415760806662898966355812932923855802947234351387973196319378386385334430664781111048444760971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a6cb709c18c10a4
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19741690906236006701884481681764982392685604757784139588901460713692107881247585786308128215555351816543864593217525139142210818973376312124230213376403052743208340942576757877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19741690906236006701884481681764982392685604757784139588901460713692107881247585786308128215555351816543864593217525139142210818973376312124230213376403052743208340942576757877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082E0AtanShifted.hi) = q11EdgeS003G039082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19741690906249417190445280168360826808134415824998573636969371645704832606037871822415760806662898966355812932923855802947234351387973196319378386385334430664781111048444760971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19741690906249417190445280168360826808134415824998573636969371645704832606037871822415760806662898966355812932923855802947234351387973196319378386385334430664781111048444760971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082E0AtanShifted.lo) = q11EdgeS003G039082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082E0AtanValue_exact : atanI q11EdgeS003G039082E0AtanArgument = q11EdgeS003G039082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082E0AtanArgument q11EdgeS003G039082E0AtanMagnitude q11EdgeS003G039082E0AtanPositive q11EdgeS003G039082E0AtanValue
    q11EdgeS003G039082E0AtanMagnitude_exact q11EdgeS003G039082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082E0AtanArgument = N3.frac (11986097245104822867241) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (0 : Int) * 2830772015650000000000 ≤ (11986097245104822867241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11986097245104822867241 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082E0AtanPositive.lo = N3.frac (19741690906236006701884481681764982392685604757784139588901460713692107881247585786308128215555351816543864593217525139142210818973376312124230213376403052743208340942576757877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_830052973a99f89c
  have hBridge10 : q11EdgeS003G039082E0AtanPositive.hi = N3.frac (19741690906249417190445280168360826808134415824998573636969371645704832606037871822415760806662898966355812932923855802947234351387973196319378386385334430664781111048444760971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a6cb709c18c10a4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1472108265756 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19741690906236006701884481681764982392685604757784139588901460713692107881247585786308128215555351816543864593217525139142210818973376312124230213376403052743208340942576757877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3158425846873976544717734454242492688704989968351479680404751405603025938963489046005471036099731673552797685466573282201810844983093154642739721677495926472957197164899991552 rfl
  have hInt13 : (19741690906236006701884481681764982392685604757784139588901460713692107881247585786308128215555351816543864593217525139142210818973376312124230213376403052743208340942576757877 : Int) * 1099511627776 < ((1472108265756 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11586562146394194508756678535117427692454874128049505663822734561986008746941367486466219094782303602333371383186021057659208287127847598365978630848848265527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G039082E0AtanPositive.lo) = N3.frac (1472108265756) 1099511627776 := root129_rdn_cert (1472108265756 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1472108265758 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19741690906249417190445280168360826808134415824998573636969371645704832606037871822415760806662898966355812932923855802947234351387973196319378386385334430664781111048444760971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3158425960360777030557531732244030424371252105696270985273495537183011046404453899941570273622347682194870589178008953499711557137287748196628493982255859613317128443444330495 rfl
  have hInt17 : (19741690906249417190445280168360826808134415824998573636969371645704832606037871822415760806662898966355812932923855802947234351387973196319378386385334430664781111048444760971 : Int) * 1099511627776 ≤ (1472108265758 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11586562032907394022916881257115889956788611990704714358953990430406023639500402632530119857259687593691298479474585386361307574973653004812089858544088332386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G039082E0AtanPositive.hi) = N3.frac (1472108265758) 1099511627776 := root129_rup_cert (1472108265758 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082E0AtanValue.lo = N3.frac (368027066439) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G039082E0AtanValue.hi = N3.frac (736054132879) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1472108265756 : Int) * 274877906944 = (368027066439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082E0AtanPositive.lo) = q11EdgeS003G039082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1472108265758 : Int) * 549755813888 = (736054132879 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082E0AtanPositive.hi) = q11EdgeS003G039082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082E0 : EV := ⟨⟨((393270042145 : Rat) / 1099511627776), ((393270045207 : Rat) / 1099511627776)⟩, ⟨((1851843514909 : Rat) / 2199023255552), ((925921758809 : Rat) / 1099511627776)⟩, ⟨((368027066439 : Rat) / 274877906944), ((736054132879 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G039082E0AtU_exact : edge q11EdgeS003G039082E0U q11EdgeS003G039082Y = q11EdgeS003G039082E0 := by
  refine q11Edge082_exact q11EdgeS003G039082E0U q11EdgeS003G039082Y q11EdgeS003G039082E0LogArgument q11EdgeS003G039082E0AtanArgument q11EdgeS003G039082E0LogValue q11EdgeS003G039082E0AtanValue q11EdgeS003G039082E0
    q11EdgeS003G039082E0LogArgument_exact q11EdgeS003G039082E0AtanArgument_exact q11EdgeS003G039082E0LogValue_exact q11EdgeS003G039082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082E0U = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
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
  have hInt18 : (0 : Int) * 5305610884788130045000 ≤ (11986097245104822867241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11986097245104822867241 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082E0LogValue.lo = N3.frac (1851843514909) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G039082E0LogValue.hi = N3.frac (925921758809) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1851843514909 : Int) * (2199023255552 : Int) = (1851843514909 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E0LogValue.lo) = N3.frac (1851843514909) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (925921758809 : Int) * (1099511627776 : Int) = (925921758809 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E0LogValue.hi) = N3.frac (925921758809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082E0AtanValue.lo = N3.frac (368027066439) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G039082E0AtanValue.hi = N3.frac (736054132879) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1851843514909 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-347179740643 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E0LogValue.lo) - (1 : Rat)) = N3.frac (-347179740643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11986097245104822867241 : Int) * (-347179740643 : Int) * (11667161720558920925322244259840000 : Int) = (-4161330132877269204397186000975963 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E0LogValue.lo) - (1 : Rat))) = N3.frac (-4161330132877269204397186000975963) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2278742523546664243227000832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (368027066439 : Int) * (2278742523546664243227000832 : Int) = (1627813626058257027766171875 : Int) * 1061122176957626009 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082E0AtanValue.lo) = N3.frac (1627813626058257027766171875) (2278742523546664243227000832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2278742523546664243227000832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4161330132877269204397186000975963 : Int) * 2278742523546664243227000832 + (1627813626058257027766171875 : Int) * 11667161720558920925322244259840000) * (11667161720558920925322244259840000 : Int) = (4173075632541006777765613999024037 : Int) * 11667161720558920925322244259840000 * 2278742523546664243227000832 := rfl
  have hBridge57 : ((q11EdgeS003G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082E0AtanValue.lo)) = N3.frac (4173075632541006777765613999024037) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((925921758809 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-173589868967 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E0LogValue.hi) - (1 : Rat)) = N3.frac (-173589868967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11986097245104822867241 : Int) * (-173589868967 : Int) * (5833580860279460462661122129920000 : Int) = (-2080665050203465883704110426810047 : Int) * 5305610884788130045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E0LogValue.hi) - (1 : Rat))) = N3.frac (-2080665050203465883704110426810047) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (736054132879 : Int) * (4557485047093328486454001664 : Int) = (3255627252120937136806796875 : Int) * 1061122176957626009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082E0AtanValue.hi) = N3.frac (3255627252120937136806796875) (4557485047093328486454001664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2080665050203465883704110426810047 : Int) * 4557485047093328486454001664 + (3255627252120937136806796875 : Int) * 5833580860279460462661122129920000) * (5833580860279460462661122129920000 : Int) = (2086537832511333651408589573189953 : Int) * 5833580860279460462661122129920000 * 4557485047093328486454001664 := rfl
  have hBridge77 : ((q11EdgeS003G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082E0AtanValue.hi)) = N3.frac (2086537832511333651408589573189953) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11667161720558920925322244259840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (393270042145 : Int) * 11667161720558920925322244259840000 ≤ (4173075632541006777765613999024037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10785652033717534493750666264051712 rfl
  have hInt80 : (4173075632541006777765613999024037 : Int) * 1099511627776 < ((393270042145 : Int)+1) * 11667161720558920925322244259840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 881509686841386431571577995788287 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082E0AtanValue.lo))) = N3.frac (393270042145) 1099511627776 := root129_rdn_cert (393270042145 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5833580860279460462661122129920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((393270045207 : Int)-1) * 5833580860279460462661122129920000 < (2086537832511333651408589573189953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5783531084874901794060906715414527 rfl
  have hInt84 : (2086537832511333651408589573189953 : Int) * 1099511627776 ≤ (393270045207 : Int) * 5833580860279460462661122129920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50049775404558668600215414505472 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082E0AtanValue.hi))) = N3.frac (393270045207) 1099511627776 := root129_rup_cert (393270045207 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082E0.g.lo = N3.frac (393270042145) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (393270042145 : Int) * 1099511627776 = (393270042145 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082E0AtanValue.lo))) = q11EdgeS003G039082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082E0.g.hi = N3.frac (393270045207) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (393270045207 : Int) * 1099511627776 = (393270045207 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082E0AtanValue.hi))) = q11EdgeS003G039082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082E0.l.lo = N3.frac (1851843514909) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1851843514909 : Int) * 2199023255552 = (1851843514909 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E0LogValue.lo) = q11EdgeS003G039082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082E0.l.hi = N3.frac (925921758809) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (925921758809 : Int) * 1099511627776 = (925921758809 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E0LogValue.hi) = q11EdgeS003G039082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082E0.a.lo = N3.frac (368027066439) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (368027066439 : Int) * 274877906944 = (368027066439 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G039082E0AtanValue.lo = q11EdgeS003G039082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082E0.a.hi = N3.frac (736054132879) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (736054132879 : Int) * 549755813888 = (736054132879 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G039082E0AtanValue.hi = q11EdgeS003G039082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082E0_exact : edge (q11EdgeS003G039082X) q11EdgeS003G039082Y = q11EdgeS003G039082E0 := by
  rw [q11EdgeS003G039082E0U_exact]
  exact q11EdgeS003G039082E0AtU_exact

end Li2Lean.P0.Q11Data
end
