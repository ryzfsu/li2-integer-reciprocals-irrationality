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
def q11EdgeS003G039082P04U : Rat := ((8006889081513725333491 : Rat) / 5305610884788130045000)
def q11EdgeS003G039082P04LogArgument : Rat := ((72123542968250871932910756741812439166247081 : Rat) / 28149506860782284146139968527831702025000000)
def q11EdgeS003G039082P04AtanArgument : Rat := ((8006889081513725333491 : Rat) / 2830772015650000000000)
theorem q11EdgeS003G039082P04U_exact : q11EdgeS003G039082X - pinnedEdge 4 = q11EdgeS003G039082P04U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 32 - (24 : Int) * 5305610884788130045000) * (5305610884788130045000 : Int) = (8006889081513725333491 : Int) * 5305610884788130045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G039082X - pinnedEdge 4) = N3.frac (8006889081513725333491) (5305610884788130045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082P04U = N3.frac (8006889081513725333491) (5305610884788130045000) := rfl
  have hInt9 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8006889081513725333491 : Int) * 5305610884788130045000 = (8006889081513725333491 : Int) * 5305610884788130045000 := rfl
  have hBridge12 : (q11EdgeS003G039082X - pinnedEdge 4) = q11EdgeS003G039082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082P04LogArgument_exact : q11EdgeS003G039082P04U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082P04LogArgument := by
  have hBridge1 : q11EdgeS003G039082P04U = N3.frac (8006889081513725333491) (5305610884788130045000) := rfl
  have hInt2 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8006889081513725333491 : Int) * (8006889081513725333491 : Int) * (28149506860782284146139968527831702025000000 : Int) = (64110272763663708087988256741812439166247081 : Int) * 5305610884788130045000 * 5305610884788130045000 := rfl
  have hBridge6 : (q11EdgeS003G039082P04U * q11EdgeS003G039082P04U) = N3.frac (64110272763663708087988256741812439166247081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04U ^ 2) = (q11EdgeS003G039082P04U * q11EdgeS003G039082P04U) := pow_two q11EdgeS003G039082P04U
  have hBridge8 : (q11EdgeS003G039082P04U ^ 2) = N3.frac (64110272763663708087988256741812439166247081) (28149506860782284146139968527831702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((64110272763663708087988256741812439166247081 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 28149506860782284146139968527831702025000000) * (28149506860782284146139968527831702025000000 : Int) = (72123542968250871932910756741812439166247081 : Int) * 28149506860782284146139968527831702025000000 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082P04U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (72123542968250871932910756741812439166247081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082P04LogArgument = N3.frac (72123542968250871932910756741812439166247081) (28149506860782284146139968527831702025000000) := rfl
  have hInt23 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72123542968250871932910756741812439166247081 : Int) * 28149506860782284146139968527831702025000000 = (72123542968250871932910756741812439166247081 : Int) * 28149506860782284146139968527831702025000000 := rfl
  have hBridge26 : ((q11EdgeS003G039082P04U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082P04AtanArgument_exact : q11EdgeS003G039082P04U / q11EdgeS003G039082Y = q11EdgeS003G039082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G039082P04U = N3.frac (8006889081513725333491) (5305610884788130045000) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8006889081513725333491 : Int) * 1061122176957626009 * (2830772015650000000000 : Int) = (8006889081513725333491 : Int) * 5305610884788130045000 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082P04U / q11EdgeS003G039082Y) = N3.frac (8006889081513725333491) (2830772015650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082P04AtanArgument = N3.frac (8006889081513725333491) (2830772015650000000000) := rfl
  have hInt10 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8006889081513725333491 : Int) * 2830772015650000000000 = (8006889081513725333491 : Int) * 2830772015650000000000 := rfl
  have hBridge13 : (q11EdgeS003G039082P04U / q11EdgeS003G039082Y) = q11EdgeS003G039082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082P04LogK : Int := 1
def q11EdgeS003G039082P04LogDown : Rat := ((704281202173 : Rat) / 549755813888)
def q11EdgeS003G039082P04LogUp : Rat := ((1408562404347 : Rat) / 1099511627776)
def q11EdgeS003G039082P04LogY : Rat := ((154525388285 : Rat) / 1254037016061)
theorem q11EdgeS003G039082P04LogK_exact : logRed q11EdgeS003G039082P04LogArgument = q11EdgeS003G039082P04LogK := by
  have hBridge1 : q11EdgeS003G039082P04LogArgument = N3.frac (72123542968250871932910756741812439166247081) (28149506860782284146139968527831702025000000) := rfl
  have hInt2 : (28149506860782284146139968527831702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2212027497861564505919349734116059741472679 : Int) * 72123542968250871932910756741812439166247081 + (5667568568003587482189653386231428665492261 : Int) * 28149506860782284146139968527831702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082P04LogArgument.num = (72123542968250871932910756741812439166247081 : Int) ∧ q11EdgeS003G039082P04LogArgument.den = (28149506860782284146139968527831702025000000 : Nat) := N3.canonical hInt2 (-2212027497861564505919349734116059741472679) (5667568568003587482189653386231428665492261) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 72123542968250871932910756741812439166247081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (72123542968250871932910756741812439166247081 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 72123542968250871932910756741812439166247081 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28149506860782284146139968527831702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28149506860782284146139968527831702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28149506860782284146139968527831702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (56299013721564568292279937055663404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72123542968250871932910756741812439166247081 : Int) * 1 * (56299013721564568292279937055663404050000000 : Int) = (72123542968250871932910756741812439166247081 : Int) * 28149506860782284146139968527831702025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082P04LogArgument / pow2z (1 : Int)) = N3.frac (72123542968250871932910756741812439166247081) (56299013721564568292279937055663404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (56299013721564568292279937055663404050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56299013721564568292279937055663404049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (72123542968250871932910756741812439166247081 : Int) * 3 ≤ (4 : Int) * 56299013721564568292279937055663404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8825425981505657370387477997216298701258757 rfl
  have hBridge42 : (q11EdgeS003G039082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (56299013721564568292279937055663404050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56299013721564568292279937055663404049999999 rfl
  have hInt45 : (2 : Int) * 56299013721564568292279937055663404050000000 ≤ (72123542968250871932910756741812439166247081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103772601461623479214172396114110509398741243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G039082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G039082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 72123542968250871932910756741812439166247081 : Int) - (Nat.log2 28149506860782284146139968527831702025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G039082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G039082P04LogDown_exact : rdn (q11EdgeS003G039082P04LogArgument / pow2z q11EdgeS003G039082P04LogK) = q11EdgeS003G039082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G039082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P04LogArgument = N3.frac (72123542968250871932910756741812439166247081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56299013721564568292279937055663404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72123542968250871932910756741812439166247081 : Int) * 1 * (56299013721564568292279937055663404050000000 : Int) = (72123542968250871932910756741812439166247081 : Int) * 28149506860782284146139968527831702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P04LogArgument / pow2z q11EdgeS003G039082P04LogK) = N3.frac (72123542968250871932910756741812439166247081) (56299013721564568292279937055663404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56299013721564568292279937055663404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1408562404346 : Int) * 56299013721564568292279937055663404050000000 ≤ (72123542968250871932910756741812439166247081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38361183828674201707376703414430306018521856 rfl
  have hInt18 : (72123542968250871932910756741812439166247081 : Int) * 1099511627776 < ((1408562404346 : Int)+1) * 56299013721564568292279937055663404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17937829892890366584903233641233098031478143 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082P04LogArgument / pow2z q11EdgeS003G039082P04LogK)) = N3.frac (1408562404346) 1099511627776 := root129_rdn_cert (1408562404346 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P04LogDown = N3.frac (704281202173) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1408562404346 : Int) * 549755813888 = (704281202173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082P04LogArgument / pow2z q11EdgeS003G039082P04LogK)) = q11EdgeS003G039082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P04LogUp_exact : rup (q11EdgeS003G039082P04LogArgument / pow2z q11EdgeS003G039082P04LogK) = q11EdgeS003G039082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G039082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P04LogArgument = N3.frac (72123542968250871932910756741812439166247081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56299013721564568292279937055663404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72123542968250871932910756741812439166247081 : Int) * 1 * (56299013721564568292279937055663404050000000 : Int) = (72123542968250871932910756741812439166247081 : Int) * 28149506860782284146139968527831702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P04LogArgument / pow2z q11EdgeS003G039082P04LogK) = N3.frac (72123542968250871932910756741812439166247081) (56299013721564568292279937055663404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56299013721564568292279937055663404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1408562404347 : Int)-1) * 56299013721564568292279937055663404050000000 < (72123542968250871932910756741812439166247081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38361183828674201707376703414430306018521855 rfl
  have hInt18 : (72123542968250871932910756741812439166247081 : Int) * 1099511627776 ≤ (1408562404347 : Int) * 56299013721564568292279937055663404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17937829892890366584903233641233098031478144 rfl
  have hBridge19 : (rup (q11EdgeS003G039082P04LogArgument / pow2z q11EdgeS003G039082P04LogK)) = N3.frac (1408562404347) 1099511627776 := root129_rup_cert (1408562404347 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P04LogUp = N3.frac (1408562404347) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1408562404347 : Int) * 1099511627776 = (1408562404347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082P04LogArgument / pow2z q11EdgeS003G039082P04LogK)) = q11EdgeS003G039082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P04LogY_exact : logCoordinate q11EdgeS003G039082P04LogDown = q11EdgeS003G039082P04LogY := by
  have hBridge1 : q11EdgeS003G039082P04LogDown = N3.frac (704281202173) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((704281202173 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (154525388285 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082P04LogDown - (1 : Rat)) = N3.frac (154525388285) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((704281202173 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1254037016061 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082P04LogDown + (1 : Rat)) = N3.frac (1254037016061) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154525388285 : Int) * 549755813888 * (1254037016061 : Int) = (154525388285 : Int) * 549755813888 * (1254037016061 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082P04LogDown - (1 : Rat)) / (q11EdgeS003G039082P04LogDown + (1 : Rat))) = N3.frac (154525388285) (1254037016061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082P04LogDown = ((q11EdgeS003G039082P04LogDown - (1 : Rat)) / (q11EdgeS003G039082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082P04LogDown = N3.frac (154525388285) (1254037016061) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hInt23 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154525388285 : Int) * 1254037016061 = (154525388285 : Int) * 1254037016061 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082P04LogDown = q11EdgeS003G039082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082P04LogH0 : Rat := ((744401014123930968105208336287588668926582556769959746436172275390431202532060297304835424676289167623569491570535444301052 : Rat) / 740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277)
def q11EdgeS003G039082P04LogH1 : Rat := ((158428738735464434407183664801024715265409843120729683505626482078821335674295242860116908621049519 : Rat) / 470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637)
def q11EdgeS003G039082P04LogH2 : Rat := ((302756423294226033313002046341395847816106875720505523510550093205998392672 : Rat) / 1497348408692527611955421425693122021675758876206421017759723883835499088985)
def q11EdgeS003G039082P04LogH3 : Rat := ((27529344110091175754027842044832200309299629928551 : Rat) / 190428588831911065133762296566967284499893216497757)
def q11EdgeS003G039082P04LogH4 : Rat := ((1945955563864957180964884 : Rat) / 17298697214162944491512931)
def q11EdgeS003G039082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P04LogP1 : Rat := ((23878095624630015241225 : Rat) / 1572608837651176771955721)
def q11EdgeS003G039082P04LogP2 : Rat := ((570163450658975077725492873002975794939500625 : Rat) / 2473098556258585261477432422947627071427184629841)
def q11EdgeS003G039082P04LogP3 : Rat := ((13614417396504024383666743812900033584839799304149410620540413265625 : Rat) / 3889216645954617173910185521280836419937036042094600046129152945027270361)
def q11EdgeS003G039082P04LogP4 : Rat := ((325086360467349507994218491906896452244910735431211734442089444588613207528403924375390625 : Rat) / 6116216468968298809592307441012067644569649124083313439823739322435986690091378759394392187685281)
def q11EdgeS003G039082P04LogP5 : Rat := ((7762443201502314243524096092917306220854407086572812798960393063516539133138107023161670200557723382062978515625 : Rat) / 9618416072087221077666638089088747893971886115178662342266980192090578820803460210568243273518884295019892141814415442601)
def q11EdgeS003G039082P04LogP6 : Rat := ((185352361046231417490255431045373813860130972087717652858478873473338026591741975846141500747905643362218755612438558372663476806640625 : Rat) / 15126006119170482030660000477531130836172385341459214624524652065406977091860804399534285090243518054625786385368613302019290331869469962589070321)
theorem q11EdgeS003G039082P04LogH6_exact : hsum (q11EdgeS003G039082P04LogY ^ 2) 6 0 = q11EdgeS003G039082P04LogH6 := by
  have hBridge1 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hInt2 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154525388285 : Int) * (154525388285 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1254037016061 * 1254037016061 := rfl
  have hBridge6 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04LogY ^ 2) = (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) := pow_two q11EdgeS003G039082P04LogY
  have hBridge8 : (q11EdgeS003G039082P04LogY ^ 2) = N3.frac (23878095624630015241225) (1572608837651176771955721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082P04LogH5_exact : hsum (q11EdgeS003G039082P04LogY ^ 2) 5 1 = q11EdgeS003G039082P04LogH5 := by
  have hBridge1 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hInt2 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154525388285 : Int) * (154525388285 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1254037016061 * 1254037016061 := rfl
  have hBridge6 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04LogY ^ 2) = (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) := pow_two q11EdgeS003G039082P04LogY
  have hBridge8 : (q11EdgeS003G039082P04LogY ^ 2) = N3.frac (23878095624630015241225) (1572608837651176771955721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23878095624630015241225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1572608837651176771955721 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH6)) = q11EdgeS003G039082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P04LogY ^ 2) 5 0 q11EdgeS003G039082P04LogH6 q11EdgeS003G039082P04LogH5 q11EdgeS003G039082P04LogH6_exact hBridge32
theorem q11EdgeS003G039082P04LogH4_exact : hsum (q11EdgeS003G039082P04LogY ^ 2) 4 2 = q11EdgeS003G039082P04LogH4 := by
  have hBridge1 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hInt2 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154525388285 : Int) * (154525388285 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1254037016061 * 1254037016061 := rfl
  have hBridge6 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04LogY ^ 2) = (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) := pow_two q11EdgeS003G039082P04LogY
  have hBridge8 : (q11EdgeS003G039082P04LogY ^ 2) = N3.frac (23878095624630015241225) (1572608837651176771955721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P04LogH4 = N3.frac (1945955563864957180964884) (17298697214162944491512931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17298697214162944491512931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23878095624630015241225 : Int) * (1 : Int) * (17298697214162944491512931 : Int) = (23878095624630015241225 : Int) * 1572608837651176771955721 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH5) = N3.frac (23878095624630015241225) (17298697214162944491512931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17298697214162944491512931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17298697214162944491512931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17298697214162944491512931 + (23878095624630015241225 : Int) * 9) * (17298697214162944491512931 : Int) = (1945955563864957180964884 : Int) * 9 * 17298697214162944491512931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH5)) = N3.frac (1945955563864957180964884) (17298697214162944491512931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17298697214162944491512931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17298697214162944491512931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1945955563864957180964884 : Int) * 17298697214162944491512931 = (1945955563864957180964884 : Int) * 17298697214162944491512931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH5)) = q11EdgeS003G039082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P04LogY ^ 2) 4 1 q11EdgeS003G039082P04LogH5 q11EdgeS003G039082P04LogH4 q11EdgeS003G039082P04LogH5_exact hBridge32
theorem q11EdgeS003G039082P04LogH3_exact : hsum (q11EdgeS003G039082P04LogY ^ 2) 3 3 = q11EdgeS003G039082P04LogH3 := by
  have hBridge1 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hInt2 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154525388285 : Int) * (154525388285 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1254037016061 * 1254037016061 := rfl
  have hBridge6 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04LogY ^ 2) = (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) := pow_two q11EdgeS003G039082P04LogY
  have hBridge8 : (q11EdgeS003G039082P04LogY ^ 2) = N3.frac (23878095624630015241225) (1572608837651176771955721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P04LogH3 = N3.frac (27529344110091175754027842044832200309299629928551) (190428588831911065133762296566967284499893216497757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P04LogH4 = N3.frac (1945955563864957180964884) (17298697214162944491512931) := rfl
  have hInt19 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17298697214162944491512931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27204084118844437876251756652423897785699030928251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23878095624630015241225 : Int) * (1945955563864957180964884 : Int) * (27204084118844437876251756652423897785699030928251 : Int) = (46465713035248268253726484629757503371514142900 : Int) * 1572608837651176771955721 * 17298697214162944491512931 := rfl
  have hBridge23 : ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH4) = N3.frac (46465713035248268253726484629757503371514142900) (27204084118844437876251756652423897785699030928251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27204084118844437876251756652423897785699030928251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (190428588831911065133762296566967284499893216497757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27204084118844437876251756652423897785699030928251 + (46465713035248268253726484629757503371514142900 : Int) * 7) * (190428588831911065133762296566967284499893216497757 : Int) = (27529344110091175754027842044832200309299629928551 : Int) * 7 * 27204084118844437876251756652423897785699030928251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH4)) = N3.frac (27529344110091175754027842044832200309299629928551) (190428588831911065133762296566967284499893216497757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (190428588831911065133762296566967284499893216497757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (190428588831911065133762296566967284499893216497757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27529344110091175754027842044832200309299629928551 : Int) * 190428588831911065133762296566967284499893216497757 = (27529344110091175754027842044832200309299629928551 : Int) * 190428588831911065133762296566967284499893216497757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH4)) = q11EdgeS003G039082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P04LogY ^ 2) 3 2 q11EdgeS003G039082P04LogH4 q11EdgeS003G039082P04LogH3 q11EdgeS003G039082P04LogH4_exact hBridge32
theorem q11EdgeS003G039082P04LogH2_exact : hsum (q11EdgeS003G039082P04LogY ^ 2) 2 4 = q11EdgeS003G039082P04LogH2 := by
  have hBridge1 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hInt2 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154525388285 : Int) * (154525388285 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1254037016061 * 1254037016061 := rfl
  have hBridge6 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04LogY ^ 2) = (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) := pow_two q11EdgeS003G039082P04LogY
  have hBridge8 : (q11EdgeS003G039082P04LogY ^ 2) = N3.frac (23878095624630015241225) (1572608837651176771955721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P04LogH2 = N3.frac (302756423294226033313002046341395847816106875720505523510550093205998392672) (1497348408692527611955421425693122021675758876206421017759723883835499088985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P04LogH3 = N3.frac (27529344110091175754027842044832200309299629928551) (190428588831911065133762296566967284499893216497757) := rfl
  have hInt19 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (190428588831911065133762296566967284499893216497757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (299469681738505522391084285138624404335151775241284203551944776767099817797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23878095624630015241225 : Int) * (27529344110091175754027842044832200309299629928551 : Int) * (299469681738505522391084285138624404335151775241284203551944776767099817797 : Int) = (657348311144102184383552240554288696191020095844263991721063287779714975 : Int) * 1572608837651176771955721 * 190428588831911065133762296566967284499893216497757 := rfl
  have hBridge23 : ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH3) = N3.frac (657348311144102184383552240554288696191020095844263991721063287779714975) (299469681738505522391084285138624404335151775241284203551944776767099817797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (299469681738505522391084285138624404335151775241284203551944776767099817797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1497348408692527611955421425693122021675758876206421017759723883835499088985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 299469681738505522391084285138624404335151775241284203551944776767099817797 + (657348311144102184383552240554288696191020095844263991721063287779714975 : Int) * 5) * (1497348408692527611955421425693122021675758876206421017759723883835499088985 : Int) = (302756423294226033313002046341395847816106875720505523510550093205998392672 : Int) * 5 * 299469681738505522391084285138624404335151775241284203551944776767099817797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH3)) = N3.frac (302756423294226033313002046341395847816106875720505523510550093205998392672) (1497348408692527611955421425693122021675758876206421017759723883835499088985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1497348408692527611955421425693122021675758876206421017759723883835499088985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1497348408692527611955421425693122021675758876206421017759723883835499088985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (302756423294226033313002046341395847816106875720505523510550093205998392672 : Int) * 1497348408692527611955421425693122021675758876206421017759723883835499088985 = (302756423294226033313002046341395847816106875720505523510550093205998392672 : Int) * 1497348408692527611955421425693122021675758876206421017759723883835499088985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH3)) = q11EdgeS003G039082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P04LogY ^ 2) 2 3 q11EdgeS003G039082P04LogH3 q11EdgeS003G039082P04LogH2 q11EdgeS003G039082P04LogH3_exact hBridge32
theorem q11EdgeS003G039082P04LogH1_exact : hsum (q11EdgeS003G039082P04LogY ^ 2) 1 5 = q11EdgeS003G039082P04LogH1 := by
  have hBridge1 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hInt2 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154525388285 : Int) * (154525388285 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1254037016061 * 1254037016061 := rfl
  have hBridge6 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04LogY ^ 2) = (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) := pow_two q11EdgeS003G039082P04LogY
  have hBridge8 : (q11EdgeS003G039082P04LogY ^ 2) = N3.frac (23878095624630015241225) (1572608837651176771955721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P04LogH1 = N3.frac (158428738735464434407183664801024715265409843120729683505626482078821335674295242860116908621049519) (470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P04LogH2 = N3.frac (302756423294226033313002046341395847816106875720505523510550093205998392672) (1497348408692527611955421425693122021675758876206421017759723883835499088985) := rfl
  have hInt19 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1497348408692527611955421425693122021675758876206421017759723883835499088985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23878095624630015241225 : Int) * (302756423294226033313002046341395847816106875720505523510550093205998392672 : Int) * (470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637 : Int) = (1445849365278098294314440481714979054788848935924638550150506136297677295283188035660842470460640 : Int) * 1572608837651176771955721 * 1497348408692527611955421425693122021675758876206421017759723883835499088985 := rfl
  have hBridge23 : ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH2) = N3.frac (1445849365278098294314440481714979054788848935924638550150506136297677295283188035660842470460640) (470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637 + (1445849365278098294314440481714979054788848935924638550150506136297677295283188035660842470460640 : Int) * 3) * (470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637 : Int) = (158428738735464434407183664801024715265409843120729683505626482078821335674295242860116908621049519 : Int) * 3 * 470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH2)) = N3.frac (158428738735464434407183664801024715265409843120729683505626482078821335674295242860116908621049519) (470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158428738735464434407183664801024715265409843120729683505626482078821335674295242860116908621049519 : Int) * 470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637 = (158428738735464434407183664801024715265409843120729683505626482078821335674295242860116908621049519 : Int) * 470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH2)) = q11EdgeS003G039082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P04LogY ^ 2) 1 4 q11EdgeS003G039082P04LogH2 q11EdgeS003G039082P04LogH1 q11EdgeS003G039082P04LogH2_exact hBridge32
theorem q11EdgeS003G039082P04LogH0_exact : hsum (q11EdgeS003G039082P04LogY ^ 2) 0 6 = q11EdgeS003G039082P04LogH0 := by
  have hBridge1 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hInt2 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154525388285 : Int) * (154525388285 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1254037016061 * 1254037016061 := rfl
  have hBridge6 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04LogY ^ 2) = (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) := pow_two q11EdgeS003G039082P04LogY
  have hBridge8 : (q11EdgeS003G039082P04LogY ^ 2) = N3.frac (23878095624630015241225) (1572608837651176771955721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P04LogH0 = N3.frac (744401014123930968105208336287588668926582556769959746436172275390431202532060297304835424676289167623569491570535444301052) (740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P04LogH1 = N3.frac (158428738735464434407183664801024715265409843120729683505626482078821335674295242860116908621049519) (470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637) := rfl
  have hInt19 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23878095624630015241225 : Int) * (158428738735464434407183664801024715265409843120729683505626482078821335674295242860116908621049519 : Int) * (740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277 : Int) = (3782976573214945124877203427755081090747325901202746081614800599456633330193861091080692615335076907037796650825455220775 : Int) * 1572608837651176771955721 * 470948668110559008338607672957929208631862982554415134866427927827570975137036164473368198451766637 := rfl
  have hBridge23 : ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH1) = N3.frac (3782976573214945124877203427755081090747325901202746081614800599456633330193861091080692615335076907037796650825455220775) (740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277 + (3782976573214945124877203427755081090747325901202746081614800599456633330193861091080692615335076907037796650825455220775 : Int) * 1) * (740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277 : Int) = (744401014123930968105208336287588668926582556769959746436172275390431202532060297304835424676289167623569491570535444301052 : Int) * 1 * 740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH1)) = N3.frac (744401014123930968105208336287588668926582556769959746436172275390431202532060297304835424676289167623569491570535444301052) (740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (744401014123930968105208336287588668926582556769959746436172275390431202532060297304835424676289167623569491570535444301052 : Int) * 740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277 = (744401014123930968105208336287588668926582556769959746436172275390431202532060297304835424676289167623569491570535444301052 : Int) * 740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P04LogY ^ 2) * q11EdgeS003G039082P04LogH1)) = q11EdgeS003G039082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P04LogY ^ 2) 0 5 q11EdgeS003G039082P04LogH1 q11EdgeS003G039082P04LogH0 q11EdgeS003G039082P04LogH1_exact hBridge32
theorem q11EdgeS003G039082P04LogP0_exact : (q11EdgeS003G039082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P04LogP0 := by
  have hBridge1 : q11EdgeS003G039082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082P04LogP1_exact : (q11EdgeS003G039082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P04LogP1 := by
  have hBridge1 : q11EdgeS003G039082P04LogP1 = N3.frac (23878095624630015241225) (1572608837651176771955721) := rfl
  have hBridge2 : q11EdgeS003G039082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hInt4 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (154525388285 : Int) * (154525388285 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1254037016061 * 1254037016061 := rfl
  have hBridge8 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P04LogY ^ 2) = (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) := pow_two q11EdgeS003G039082P04LogY
  have hBridge10 : (q11EdgeS003G039082P04LogY ^ 2) = N3.frac (23878095624630015241225) (1572608837651176771955721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23878095624630015241225 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1 * 1572608837651176771955721 := rfl
  have hBridge15 : (q11EdgeS003G039082P04LogP0 * (q11EdgeS003G039082P04LogY ^ 2)) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23878095624630015241225 : Int) * 1572608837651176771955721 = (23878095624630015241225 : Int) * 1572608837651176771955721 := rfl
  have hBridge19 : (q11EdgeS003G039082P04LogP0 * (q11EdgeS003G039082P04LogY ^ 2)) = q11EdgeS003G039082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P04LogY ^ 2) 0 q11EdgeS003G039082P04LogP0 q11EdgeS003G039082P04LogP1 q11EdgeS003G039082P04LogP0_exact hBridge19
theorem q11EdgeS003G039082P04LogP2_exact : (q11EdgeS003G039082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P04LogP2 := by
  have hBridge1 : q11EdgeS003G039082P04LogP2 = N3.frac (570163450658975077725492873002975794939500625) (2473098556258585261477432422947627071427184629841) := rfl
  have hBridge2 : q11EdgeS003G039082P04LogP1 = N3.frac (23878095624630015241225) (1572608837651176771955721) := rfl
  have hBridge3 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hInt4 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (154525388285 : Int) * (154525388285 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1254037016061 * 1254037016061 := rfl
  have hBridge8 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P04LogY ^ 2) = (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) := pow_two q11EdgeS003G039082P04LogY
  have hBridge10 : (q11EdgeS003G039082P04LogY ^ 2) = N3.frac (23878095624630015241225) (1572608837651176771955721) := hBridge9.trans hBridge8
  have hInt11 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2473098556258585261477432422947627071427184629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23878095624630015241225 : Int) * (23878095624630015241225 : Int) * (2473098556258585261477432422947627071427184629841 : Int) = (570163450658975077725492873002975794939500625 : Int) * 1572608837651176771955721 * 1572608837651176771955721 := rfl
  have hBridge15 : (q11EdgeS003G039082P04LogP1 * (q11EdgeS003G039082P04LogY ^ 2)) = N3.frac (570163450658975077725492873002975794939500625) (2473098556258585261477432422947627071427184629841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2473098556258585261477432422947627071427184629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2473098556258585261477432422947627071427184629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (570163450658975077725492873002975794939500625 : Int) * 2473098556258585261477432422947627071427184629841 = (570163450658975077725492873002975794939500625 : Int) * 2473098556258585261477432422947627071427184629841 := rfl
  have hBridge19 : (q11EdgeS003G039082P04LogP1 * (q11EdgeS003G039082P04LogY ^ 2)) = q11EdgeS003G039082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P04LogY ^ 2) 1 q11EdgeS003G039082P04LogP1 q11EdgeS003G039082P04LogP2 q11EdgeS003G039082P04LogP1_exact hBridge19
theorem q11EdgeS003G039082P04LogP3_exact : (q11EdgeS003G039082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P04LogP3 := by
  have hBridge1 : q11EdgeS003G039082P04LogP3 = N3.frac (13614417396504024383666743812900033584839799304149410620540413265625) (3889216645954617173910185521280836419937036042094600046129152945027270361) := rfl
  have hBridge2 : q11EdgeS003G039082P04LogP2 = N3.frac (570163450658975077725492873002975794939500625) (2473098556258585261477432422947627071427184629841) := rfl
  have hBridge3 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hInt4 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (154525388285 : Int) * (154525388285 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1254037016061 * 1254037016061 := rfl
  have hBridge8 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P04LogY ^ 2) = (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) := pow_two q11EdgeS003G039082P04LogY
  have hBridge10 : (q11EdgeS003G039082P04LogY ^ 2) = N3.frac (23878095624630015241225) (1572608837651176771955721) := hBridge9.trans hBridge8
  have hInt11 : (2473098556258585261477432422947627071427184629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3889216645954617173910185521280836419937036042094600046129152945027270361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (570163450658975077725492873002975794939500625 : Int) * (23878095624630015241225 : Int) * (3889216645954617173910185521280836419937036042094600046129152945027270361 : Int) = (13614417396504024383666743812900033584839799304149410620540413265625 : Int) * 2473098556258585261477432422947627071427184629841 * 1572608837651176771955721 := rfl
  have hBridge15 : (q11EdgeS003G039082P04LogP2 * (q11EdgeS003G039082P04LogY ^ 2)) = N3.frac (13614417396504024383666743812900033584839799304149410620540413265625) (3889216645954617173910185521280836419937036042094600046129152945027270361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3889216645954617173910185521280836419937036042094600046129152945027270361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3889216645954617173910185521280836419937036042094600046129152945027270361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13614417396504024383666743812900033584839799304149410620540413265625 : Int) * 3889216645954617173910185521280836419937036042094600046129152945027270361 = (13614417396504024383666743812900033584839799304149410620540413265625 : Int) * 3889216645954617173910185521280836419937036042094600046129152945027270361 := rfl
  have hBridge19 : (q11EdgeS003G039082P04LogP2 * (q11EdgeS003G039082P04LogY ^ 2)) = q11EdgeS003G039082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P04LogY ^ 2) 2 q11EdgeS003G039082P04LogP2 q11EdgeS003G039082P04LogP3 q11EdgeS003G039082P04LogP2_exact hBridge19
theorem q11EdgeS003G039082P04LogP4_exact : (q11EdgeS003G039082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P04LogP4 := by
  have hBridge1 : q11EdgeS003G039082P04LogP4 = N3.frac (325086360467349507994218491906896452244910735431211734442089444588613207528403924375390625) (6116216468968298809592307441012067644569649124083313439823739322435986690091378759394392187685281) := rfl
  have hBridge2 : q11EdgeS003G039082P04LogP3 = N3.frac (13614417396504024383666743812900033584839799304149410620540413265625) (3889216645954617173910185521280836419937036042094600046129152945027270361) := rfl
  have hBridge3 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hInt4 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (154525388285 : Int) * (154525388285 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1254037016061 * 1254037016061 := rfl
  have hBridge8 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P04LogY ^ 2) = (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) := pow_two q11EdgeS003G039082P04LogY
  have hBridge10 : (q11EdgeS003G039082P04LogY ^ 2) = N3.frac (23878095624630015241225) (1572608837651176771955721) := hBridge9.trans hBridge8
  have hInt11 : (3889216645954617173910185521280836419937036042094600046129152945027270361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6116216468968298809592307441012067644569649124083313439823739322435986690091378759394392187685281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13614417396504024383666743812900033584839799304149410620540413265625 : Int) * (23878095624630015241225 : Int) * (6116216468968298809592307441012067644569649124083313439823739322435986690091378759394392187685281 : Int) = (325086360467349507994218491906896452244910735431211734442089444588613207528403924375390625 : Int) * 3889216645954617173910185521280836419937036042094600046129152945027270361 * 1572608837651176771955721 := rfl
  have hBridge15 : (q11EdgeS003G039082P04LogP3 * (q11EdgeS003G039082P04LogY ^ 2)) = N3.frac (325086360467349507994218491906896452244910735431211734442089444588613207528403924375390625) (6116216468968298809592307441012067644569649124083313439823739322435986690091378759394392187685281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6116216468968298809592307441012067644569649124083313439823739322435986690091378759394392187685281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6116216468968298809592307441012067644569649124083313439823739322435986690091378759394392187685281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (325086360467349507994218491906896452244910735431211734442089444588613207528403924375390625 : Int) * 6116216468968298809592307441012067644569649124083313439823739322435986690091378759394392187685281 = (325086360467349507994218491906896452244910735431211734442089444588613207528403924375390625 : Int) * 6116216468968298809592307441012067644569649124083313439823739322435986690091378759394392187685281 := rfl
  have hBridge19 : (q11EdgeS003G039082P04LogP3 * (q11EdgeS003G039082P04LogY ^ 2)) = q11EdgeS003G039082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P04LogY ^ 2) 3 q11EdgeS003G039082P04LogP3 q11EdgeS003G039082P04LogP4 q11EdgeS003G039082P04LogP3_exact hBridge19
theorem q11EdgeS003G039082P04LogP5_exact : (q11EdgeS003G039082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P04LogP5 := by
  have hBridge1 : q11EdgeS003G039082P04LogP5 = N3.frac (7762443201502314243524096092917306220854407086572812798960393063516539133138107023161670200557723382062978515625) (9618416072087221077666638089088747893971886115178662342266980192090578820803460210568243273518884295019892141814415442601) := rfl
  have hBridge2 : q11EdgeS003G039082P04LogP4 = N3.frac (325086360467349507994218491906896452244910735431211734442089444588613207528403924375390625) (6116216468968298809592307441012067644569649124083313439823739322435986690091378759394392187685281) := rfl
  have hBridge3 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hInt4 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (154525388285 : Int) * (154525388285 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1254037016061 * 1254037016061 := rfl
  have hBridge8 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P04LogY ^ 2) = (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) := pow_two q11EdgeS003G039082P04LogY
  have hBridge10 : (q11EdgeS003G039082P04LogY ^ 2) = N3.frac (23878095624630015241225) (1572608837651176771955721) := hBridge9.trans hBridge8
  have hInt11 : (6116216468968298809592307441012067644569649124083313439823739322435986690091378759394392187685281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9618416072087221077666638089088747893971886115178662342266980192090578820803460210568243273518884295019892141814415442601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (325086360467349507994218491906896452244910735431211734442089444588613207528403924375390625 : Int) * (23878095624630015241225 : Int) * (9618416072087221077666638089088747893971886115178662342266980192090578820803460210568243273518884295019892141814415442601 : Int) = (7762443201502314243524096092917306220854407086572812798960393063516539133138107023161670200557723382062978515625 : Int) * 6116216468968298809592307441012067644569649124083313439823739322435986690091378759394392187685281 * 1572608837651176771955721 := rfl
  have hBridge15 : (q11EdgeS003G039082P04LogP4 * (q11EdgeS003G039082P04LogY ^ 2)) = N3.frac (7762443201502314243524096092917306220854407086572812798960393063516539133138107023161670200557723382062978515625) (9618416072087221077666638089088747893971886115178662342266980192090578820803460210568243273518884295019892141814415442601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9618416072087221077666638089088747893971886115178662342266980192090578820803460210568243273518884295019892141814415442601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9618416072087221077666638089088747893971886115178662342266980192090578820803460210568243273518884295019892141814415442601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7762443201502314243524096092917306220854407086572812798960393063516539133138107023161670200557723382062978515625 : Int) * 9618416072087221077666638089088747893971886115178662342266980192090578820803460210568243273518884295019892141814415442601 = (7762443201502314243524096092917306220854407086572812798960393063516539133138107023161670200557723382062978515625 : Int) * 9618416072087221077666638089088747893971886115178662342266980192090578820803460210568243273518884295019892141814415442601 := rfl
  have hBridge19 : (q11EdgeS003G039082P04LogP4 * (q11EdgeS003G039082P04LogY ^ 2)) = q11EdgeS003G039082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P04LogY ^ 2) 4 q11EdgeS003G039082P04LogP4 q11EdgeS003G039082P04LogP5 q11EdgeS003G039082P04LogP4_exact hBridge19
theorem q11EdgeS003G039082P04LogP6_exact : (q11EdgeS003G039082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P04LogP6 := by
  have hBridge1 : q11EdgeS003G039082P04LogP6 = N3.frac (185352361046231417490255431045373813860130972087717652858478873473338026591741975846141500747905643362218755612438558372663476806640625) (15126006119170482030660000477531130836172385341459214624524652065406977091860804399534285090243518054625786385368613302019290331869469962589070321) := rfl
  have hBridge2 : q11EdgeS003G039082P04LogP5 = N3.frac (7762443201502314243524096092917306220854407086572812798960393063516539133138107023161670200557723382062978515625) (9618416072087221077666638089088747893971886115178662342266980192090578820803460210568243273518884295019892141814415442601) := rfl
  have hBridge3 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hInt4 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (154525388285 : Int) * (154525388285 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1254037016061 * 1254037016061 := rfl
  have hBridge8 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P04LogY ^ 2) = (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) := pow_two q11EdgeS003G039082P04LogY
  have hBridge10 : (q11EdgeS003G039082P04LogY ^ 2) = N3.frac (23878095624630015241225) (1572608837651176771955721) := hBridge9.trans hBridge8
  have hInt11 : (9618416072087221077666638089088747893971886115178662342266980192090578820803460210568243273518884295019892141814415442601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15126006119170482030660000477531130836172385341459214624524652065406977091860804399534285090243518054625786385368613302019290331869469962589070321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7762443201502314243524096092917306220854407086572812798960393063516539133138107023161670200557723382062978515625 : Int) * (23878095624630015241225 : Int) * (15126006119170482030660000477531130836172385341459214624524652065406977091860804399534285090243518054625786385368613302019290331869469962589070321 : Int) = (185352361046231417490255431045373813860130972087717652858478873473338026591741975846141500747905643362218755612438558372663476806640625 : Int) * 9618416072087221077666638089088747893971886115178662342266980192090578820803460210568243273518884295019892141814415442601 * 1572608837651176771955721 := rfl
  have hBridge15 : (q11EdgeS003G039082P04LogP5 * (q11EdgeS003G039082P04LogY ^ 2)) = N3.frac (185352361046231417490255431045373813860130972087717652858478873473338026591741975846141500747905643362218755612438558372663476806640625) (15126006119170482030660000477531130836172385341459214624524652065406977091860804399534285090243518054625786385368613302019290331869469962589070321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15126006119170482030660000477531130836172385341459214624524652065406977091860804399534285090243518054625786385368613302019290331869469962589070321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15126006119170482030660000477531130836172385341459214624524652065406977091860804399534285090243518054625786385368613302019290331869469962589070321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185352361046231417490255431045373813860130972087717652858478873473338026591741975846141500747905643362218755612438558372663476806640625 : Int) * 15126006119170482030660000477531130836172385341459214624524652065406977091860804399534285090243518054625786385368613302019290331869469962589070321 = (185352361046231417490255431045373813860130972087717652858478873473338026591741975846141500747905643362218755612438558372663476806640625 : Int) * 15126006119170482030660000477531130836172385341459214624524652065406977091860804399534285090243518054625786385368613302019290331869469962589070321 := rfl
  have hBridge19 : (q11EdgeS003G039082P04LogP5 * (q11EdgeS003G039082P04LogY ^ 2)) = q11EdgeS003G039082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P04LogY ^ 2) 5 q11EdgeS003G039082P04LogP5 q11EdgeS003G039082P04LogP6 q11EdgeS003G039082P04LogP5_exact hBridge19
def q11EdgeS003G039082P04LogPositive : QI := ⟨((517238135165 : Rat) / 549755813888), ((517238135169 : Rat) / 549755813888)⟩
theorem q11EdgeS003G039082P04LogPositive_exact : logPos q11EdgeS003G039082P04LogArgument q11EdgeS003G039082P04LogK = q11EdgeS003G039082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082P04LogArgument q11EdgeS003G039082P04LogK q11EdgeS003G039082P04LogDown q11EdgeS003G039082P04LogUp q11EdgeS003G039082P04LogY q11EdgeS003G039082P04LogH0 q11EdgeS003G039082P04LogP6 q11EdgeS003G039082P04LogPositive
    q11EdgeS003G039082P04LogDown_exact q11EdgeS003G039082P04LogUp_exact q11EdgeS003G039082P04LogY_exact q11EdgeS003G039082P04LogH0_exact q11EdgeS003G039082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P04LogDown = N3.frac (704281202173) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G039082P04LogUp = N3.frac (1408562404347) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082P04LogY = N3.frac (154525388285) (1254037016061) := rfl
  have hBridge7 : q11EdgeS003G039082P04LogH0 = N3.frac (744401014123930968105208336287588668926582556769959746436172275390431202532060297304835424676289167623569491570535444301052) (740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277) := rfl
  have hBridge8 : q11EdgeS003G039082P04LogP6 = N3.frac (185352361046231417490255431045373813860130972087717652858478873473338026591741975846141500747905643362218755612438558372663476806640625) (15126006119170482030660000477531130836172385341459214624524652065406977091860804399534285090243518054625786385368613302019290331869469962589070321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (704281202173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 704281202172 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1254037016061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254037016060 rfl
  have hInt15 : (0 : Int) * 1254037016061 ≤ (154525388285 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154525388285 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G039082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (928762433851053570412235557945245457850674559644313065436734374708996978456043536021365174958637436690870908100243907681725462867328897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (154525388285 : Int) * (744401014123930968105208336287588668926582556769959746436172275390431202532060297304835424676289167623569491570535444301052 : Int) * (928762433851053570412235557945245457850674559644313065436734374708996978456043536021365174958637436690870908100243907681725462867328897 : Int) = (115028855747248201956993268895658494492246483742986085241869665823858331544846092602062233006126454059971526402617023995975050733975820 : Int) * 1254037016061 * 740618037550716022980331132859833587835835230868757000354557474790974569201866436213754732060954090716531694919709989080277 := rfl
  have hBridge21 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogH0) = N3.frac (115028855747248201956993268895658494492246483742986085241869665823858331544846092602062233006126454059971526402617023995975050733975820) (928762433851053570412235557945245457850674559644313065436734374708996978456043536021365174958637436690870908100243907681725462867328897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (928762433851053570412235557945245457850674559644313065436734374708996978456043536021365174958637436690870908100243907681725462867328897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (928762433851053570412235557945245457850674559644313065436734374708996978456043536021365174958637436690870908100243907681725462867328897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (115028855747248201956993268895658494492246483742986085241869665823858331544846092602062233006126454059971526402617023995975050733975820 : Int) * (928762433851053570412235557945245457850674559644313065436734374708996978456043536021365174958637436690870908100243907681725462867328897 : Int) = (230057711494496403913986537791316988984492967485972170483739331647716663089692185204124466012252908119943052805234047991950101467951640 : Int) * 1 * 928762433851053570412235557945245457850674559644313065436734374708996978456043536021365174958637436690870908100243907681725462867328897 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogH0)) = N3.frac (230057711494496403913986537791316988984492967485972170483739331647716663089692185204124466012252908119943052805234047991950101467951640) (928762433851053570412235557945245457850674559644313065436734374708996978456043536021365174958637436690870908100243907681725462867328897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15126006119170482030660000477531130836172385341459214624524652065406977091860804399534285090243518054625786385368613302019290331869469962589070321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18968571578604978054279886913271974390028601956212170099271467186637206153847306639155155732633863485069900756693254854829663033638416523630867047278935425581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154525388285 : Int) * (185352361046231417490255431045373813860130972087717652858478873473338026591741975846141500747905643362218755612438558372663476806640625 : Int) * (18968571578604978054279886913271974390028601956212170099271467186637206153847306639155155732633863485069900756693254854829663033638416523630867047278935425581 : Int) = (28641645560210418623647660686116432039708053142809067387405288077936945154144583992158106822122737441089586110121591208241461483184234444580078125 : Int) * 1254037016061 * 15126006119170482030660000477531130836172385341459214624524652065406977091860804399534285090243518054625786385368613302019290331869469962589070321 := rfl
  have hBridge31 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogP6) = N3.frac (28641645560210418623647660686116432039708053142809067387405288077936945154144583992158106822122737441089586110121591208241461483184234444580078125) (18968571578604978054279886913271974390028601956212170099271467186637206153847306639155155732633863485069900756693254854829663033638416523630867047278935425581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1254037016061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (154525388285 : Int) * (154525388285 : Int) * (1572608837651176771955721 : Int) = (23878095624630015241225 : Int) * 1254037016061 * 1254037016061 := rfl
  have hBridge36 : (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) = N3.frac (23878095624630015241225) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G039082P04LogY ^ 2) = (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogY) := pow_two q11EdgeS003G039082P04LogY
  have hBridge38 : (q11EdgeS003G039082P04LogY ^ 2) = N3.frac (23878095624630015241225) (1572608837651176771955721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1572608837651176771955721 - (23878095624630015241225 : Int) * 1) * (1572608837651176771955721 : Int) = (1548730742026546756714496 : Int) * 1 * 1572608837651176771955721 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G039082P04LogY ^ 2)) = N3.frac (1548730742026546756714496) (1572608837651176771955721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (18968571578604978054279886913271974390028601956212170099271467186637206153847306639155155732633863485069900756693254854829663033638416523630867047278935425581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1572608837651176771955721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18680557575902905765757115908426348076957946567503590526453101014329286407850436331305999543658650013439949562335703492410574998162557049266749752172248825856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1548730742026546756714496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (28641645560210418623647660686116432039708053142809067387405288077936945154144583992158106822122737441089586110121591208241461483184234444580078125 : Int) * 1572608837651176771955721 * (18680557575902905765757115908426348076957946567503590526453101014329286407850436331305999543658650013439949562335703492410574998162557049266749752172248825856 : Int) = (28641645560210418623647660686116432039708053142809067387405288077936945154144583992158106822122737441089586110121591208241461483184234444580078125 : Int) * 18968571578604978054279886913271974390028601956212170099271467186637206153847306639155155732633863485069900756693254854829663033638416523630867047278935425581 * (1548730742026546756714496 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogP6) / ((1 : Rat) - (q11EdgeS003G039082P04LogY ^ 2))) = N3.frac (28641645560210418623647660686116432039708053142809067387405288077936945154144583992158106822122737441089586110121591208241461483184234444580078125) (18680557575902905765757115908426348076957946567503590526453101014329286407850436331305999543658650013439949562335703492410574998162557049266749752172248825856) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18680557575902905765757115908426348076957946567503590526453101014329286407850436331305999543658650013439949562335703492410574998162557049266749752172248825856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9340278787951452882878557954213174038478973283751795263226550507164643203925218165652999771829325006719974781167851746205287499081278524633374876086124412928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (28641645560210418623647660686116432039708053142809067387405288077936945154144583992158106822122737441089586110121591208241461483184234444580078125 : Int) * (9340278787951452882878557954213174038478973283751795263226550507164643203925218165652999771829325006719974781167851746205287499081278524633374876086124412928 : Int) = (28641645560210418623647660686116432039708053142809067387405288077936945154144583992158106822122737441089586110121591208241461483184234444580078125 : Int) * 1 * 18680557575902905765757115908426348076957946567503590526453101014329286407850436331305999543658650013439949562335703492410574998162557049266749752172248825856 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogP6) / ((1 : Rat) - (q11EdgeS003G039082P04LogY ^ 2)))) = N3.frac (28641645560210418623647660686116432039708053142809067387405288077936945154144583992158106822122737441089586110121591208241461483184234444580078125) (9340278787951452882878557954213174038478973283751795263226550507164643203925218165652999771829325006719974781167851746205287499081278524633374876086124412928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G039082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G039082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G039082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G039082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1408562404347 : Int) * 549755813888 - (704281202173 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G039082P04LogUp - q11EdgeS003G039082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1408562404346 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (704281202173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1408562404346 : Int) = (1 : Int) * 1099511627776 * (704281202173 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G039082P04LogUp - q11EdgeS003G039082P04LogDown) / q11EdgeS003G039082P04LogDown) = N3.frac (1) (1408562404346) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (928762433851053570412235557945245457850674559644313065436734374708996978456043536021365174958637436690870908100243907681725462867328897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (9340278787951452882878557954213174038478973283751795263226550507164643203925218165652999771829325006719974781167851746205287499081278524633374876086124412928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (239733822224087290660549654158138133654293647616296078422814796350559175567413932918426994143619341839146019383308194819269045809752815465589955152877193265152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((230057711494496403913986537791316988984492967485972170483739331647716663089692185204124466012252908119943052805234047991950101467951640 : Int) * 9340278787951452882878557954213174038478973283751795263226550507164643203925218165652999771829325006719974781167851746205287499081278524633374876086124412928 - (28641645560210418623647660686116432039708053142809067387405288077936945154144583992158106822122737441089586110121591208241461483184234444580078125 : Int) * 928762433851053570412235557945245457850674559644313065436734374708996978456043536021365174958637436690870908100243907681725462867328897) * (239733822224087290660549654158138133654293647616296078422814796350559175567413932918426994143619341839146019383308194819269045809752815465589955152877193265152 : Int) = (59382908371231636205184296065511568329742714304197893325611640264861882965910921784365011539895214831019002172151452194343376813238323871801306933476680490365 : Int) * 928762433851053570412235557945245457850674559644313065436734374708996978456043536021365174958637436690870908100243907681725462867328897 * 9340278787951452882878557954213174038478973283751795263226550507164643203925218165652999771829325006719974781167851746205287499081278524633374876086124412928 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogP6) / ((1 : Rat) - (q11EdgeS003G039082P04LogY ^ 2))))) = N3.frac (59382908371231636205184296065511568329742714304197893325611640264861882965910921784365011539895214831019002172151452194343376813238323871801306933476680490365) (239733822224087290660549654158138133654293647616296078422814796350559175567413932918426994143619341839146019383308194819269045809752815465589955152877193265152) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G039082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (239733822224087290660549654158138133654293647616296078422814796350559175567413932918426994143619341839146019383308194819269045809752815465589955152877193265152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (114313994514506955461764170722073618724009345825336493693740270781783664497096029719556328841981573981831559840826127442965052513958366139216401649893376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((59382908371231636205184296065511568329742714304197893325611640264861882965910921784365011539895214831019002172151452194343376813238323871801306933476680490365 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 239733822224087290660549654158138133654293647616296078422814796350559175567413932918426994143619341839146019383308194819269045809752815465589955152877193265152) * (114313994514506955461764170722073618724009345825336493693740270781783664497096029719556328841981573981831559840826127442965052513958366139216401649893376000000000000000000000 : Int) = (107552400269850205928502681338567247455382561177743720795883672781692979539961094495556771172021370733715657433654488645000797391274751023553733327954600450012719436654112417 : Int) * 239733822224087290660549654158138133654293647616296078422814796350559175567413932918426994143619341839146019383308194819269045809752815465589955152877193265152 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogP6) / ((1 : Rat) - (q11EdgeS003G039082P04LogY ^ 2))))) + ((q11EdgeS003G039082P04LogK : Rat) * L2.lo)) = N3.frac (107552400269850205928502681338567247455382561177743720795883672781692979539961094495556771172021370733715657433654488645000797391274751023553733327954600450012719436654112417) (114313994514506955461764170722073618724009345825336493693740270781783664497096029719556328841981573981831559840826127442965052513958366139216401649893376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (928762433851053570412235557945245457850674559644313065436734374708996978456043536021365174958637436690870908100243907681725462867328897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (9340278787951452882878557954213174038478973283751795263226550507164643203925218165652999771829325006719974781167851746205287499081278524633374876086124412928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (719201466672261871981648962474414400962880942848888235268444389051677526702241798755280982430858025517438058149924584457807137429258446396769865458631579795456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((230057711494496403913986537791316988984492967485972170483739331647716663089692185204124466012252908119943052805234047991950101467951640 : Int) * 9340278787951452882878557954213174038478973283751795263226550507164643203925218165652999771829325006719974781167851746205287499081278524633374876086124412928 + (28641645560210418623647660686116432039708053142809067387405288077936945154144583992158106822122737441089586110121591208241461483184234444580078125 : Int) * 928762433851053570412235557945245457850674559644313065436734374708996978456043536021365174958637436690870908100243907681725462867328897) * (719201466672261871981648962474414400962880942848888235268444389051677526702241798755280982430858025517438058149924584457807137429258446396769865458631579795456 : Int) = (178148725118105722031825292664576444734890073446708720160827517172246063261735054906833300554477992943663908082382152843988855485784156683814292904895373502345 : Int) * 928762433851053570412235557945245457850674559644313065436734374708996978456043536021365174958637436690870908100243907681725462867328897 * 9340278787951452882878557954213174038478973283751795263226550507164643203925218165652999771829325006719974781167851746205287499081278524633374876086124412928 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogP6) / ((1 : Rat) - (q11EdgeS003G039082P04LogY ^ 2))))) = N3.frac (178148725118105722031825292664576444734890073446708720160827517172246063261735054906833300554477992943663908082382152843988855485784156683814292904895373502345) (719201466672261871981648962474414400962880942848888235268444389051677526702241798755280982430858025517438058149924584457807137429258446396769865458631579795456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (719201466672261871981648962474414400962880942848888235268444389051677526702241798755280982430858025517438058149924584457807137429258446396769865458631579795456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1408562404346 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (719201466672261871981648962474414400962880942848888235268444389051677526702241798755280982430858025517438058149924584457807137429258446396769865458631579795456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((178148725118105722031825292664576444734890073446708720160827517172246063261735054906833300554477992943663908082382152843988855485784156683814292904895373502345 : Int) * 1408562404346 + (1 : Int) * 719201466672261871981648962474414400962880942848888235268444389051677526702241798755280982430858025517438058149924584457807137429258446396769865458631579795456) * (719201466672261871981648962474414400962880942848888235268444389051677526702241798755280982430858025517438058149924584457807137429258446396769865458631579795456 : Int) = (178148725118616314579555678382344711609721835648329352952534592501325907370076066303880535570255780000780153323125648653531046727143037200917094824830189823881 : Int) * 719201466672261871981648962474414400962880942848888235268444389051677526702241798755280982430858025517438058149924584457807137429258446396769865458631579795456 * 1408562404346 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogP6) / ((1 : Rat) - (q11EdgeS003G039082P04LogY ^ 2))))) + ((q11EdgeS003G039082P04LogUp - q11EdgeS003G039082P04LogDown) / q11EdgeS003G039082P04LogDown)) = N3.frac (178148725118616314579555678382344711609721835648329352952534592501325907370076066303880535570255780000780153323125648653531046727143037200917094824830189823881) (719201466672261871981648962474414400962880942848888235268444389051677526702241798755280982430858025517438058149924584457807137429258446396769865458631579795456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G039082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (719201466672261871981648962474414400962880942848888235268444389051677526702241798755280982430858025517438058149924584457807137429258446396769865458631579795456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (342941983543520866385292512166220856172028037476009481081220812345350993491288089158668986525944721945494679522478382328895157541875098417649204949680128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((178148725118616314579555678382344711609721835648329352952534592501325907370076066303880535570255780000780153323125648653531046727143037200917094824830189823881 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 719201466672261871981648962474414400962880942848888235268444389051677526702241798755280982430858025517438058149924584457807137429258446396769865458631579795456) * (342941983543520866385292512166220856172028037476009481081220812345350993491288089158668986525944721945494679522478382328895157541875098417649204949680128000000000000000000000 : Int) = (322657200811897327020089987361955265473903030641218607921719389473918978210533720526921653656059867066067792436605589203138585614060339997107628836817429317482945271259673629 : Int) * 719201466672261871981648962474414400962880942848888235268444389051677526702241798755280982430858025517438058149924584457807137429258446396769865458631579795456 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogP6) / ((1 : Rat) - (q11EdgeS003G039082P04LogY ^ 2))))) + ((q11EdgeS003G039082P04LogUp - q11EdgeS003G039082P04LogDown) / q11EdgeS003G039082P04LogDown)) + ((q11EdgeS003G039082P04LogK : Rat) * L2.hi)) = N3.frac (322657200811897327020089987361955265473903030641218607921719389473918978210533720526921653656059867066067792436605589203138585614060339997107628836817429317482945271259673629) (342941983543520866385292512166220856172028037476009481081220812345350993491288089158668986525944721945494679522478382328895157541875098417649204949680128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (114313994514506955461764170722073618724009345825336493693740270781783664497096029719556328841981573981831559840826127442965052513958366139216401649893376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1034476270330 : Int) * 114313994514506955461764170722073618724009345825336493693740270781783664497096029719556328841981573981831559840826127442965052513958366139216401649893376000000000000000000000 ≤ (107552400269850205928502681338567247455382561177743720795883672781692979539961094495556771172021370733715657433654488645000797391274751023553733327954600450012719436654112417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27667211207566382352592716007832079887650501704918714476755273178150708382712147967862064378390743191420751217988023326235008959542720076226338768853187699956862700163694592 rfl
  have hInt114 : (107552400269850205928502681338567247455382561177743720795883672781692979539961094495556771172021370733715657433654488645000797391274751023553733327954600450012719436654112417 : Int) * 1099511627776 < ((1034476270330 : Int)+1) * 114313994514506955461764170722073618724009345825336493693740270781783664497096029719556328841981573981831559840826127442965052513958366139216401649893376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86646783306940573109171454714241538836358844120417779216984997603632956114383881751694264463590830790410808622838104116730043554415646062990062881040188300043137299836305407 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogP6) / ((1 : Rat) - (q11EdgeS003G039082P04LogY ^ 2))))) + ((q11EdgeS003G039082P04LogK : Rat) * L2.lo))) = N3.frac (1034476270330) 1099511627776 := root129_rdn_cert (1034476270330 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (342941983543520866385292512166220856172028037476009481081220812345350993491288089158668986525944721945494679522478382328895157541875098417649204949680128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1034476270338 : Int)-1) * 342941983543520866385292512166220856172028037476009481081220812345350993491288089158668986525944721945494679522478382328895157541875098417649204949680128000000000000000000000 < (322657200811897327020089987361955265473903030641218607921719389473918978210533720526921653656059867066067792436605589203138585614060339997107628836817429317482945271259673629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262641839250216641857354146242862194729925533318346179409514682157341911441674449285083440712521124648587566537886356810832234319248242678350613588734714321445621808291119103 rfl
  have hInt118 : (322657200811897327020089987361955265473903030641218607921719389473918978210533720526921653656059867066067792436605589203138585614060339997107628836817429317482945271259673629 : Int) * 1099511627776 ≤ (1034476270338 : Int) * 342941983543520866385292512166220856172028037476009481081220812345350993491288089158668986525944721945494679522478382328895157541875098417649204949680128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80300144293304224527938365923358661442102504157663301671706130188009082049613639873585545813423597296907112984592025518062923222626855739298591360945413678554378191708880896 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogP6) / ((1 : Rat) - (q11EdgeS003G039082P04LogY ^ 2))))) + ((q11EdgeS003G039082P04LogUp - q11EdgeS003G039082P04LogDown) / q11EdgeS003G039082P04LogDown)) + ((q11EdgeS003G039082P04LogK : Rat) * L2.hi))) = N3.frac (1034476270338) 1099511627776 := root129_rup_cert (1034476270338 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G039082P04LogPositive.lo = N3.frac (517238135165) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G039082P04LogPositive.hi = N3.frac (517238135169) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1034476270330 : Int) * 549755813888 = (517238135165 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogP6) / ((1 : Rat) - (q11EdgeS003G039082P04LogY ^ 2))))) + ((q11EdgeS003G039082P04LogK : Rat) * L2.lo))) = q11EdgeS003G039082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1034476270338 : Int) * 549755813888 = (517238135169 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P04LogY * q11EdgeS003G039082P04LogP6) / ((1 : Rat) - (q11EdgeS003G039082P04LogY ^ 2))))) + ((q11EdgeS003G039082P04LogUp - q11EdgeS003G039082P04LogDown) / q11EdgeS003G039082P04LogDown)) + ((q11EdgeS003G039082P04LogK : Rat) * L2.hi))) = q11EdgeS003G039082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G039082P04LogValue : QI := ⟨((517238135165 : Rat) / 549755813888), ((517238135169 : Rat) / 549755813888)⟩
theorem q11EdgeS003G039082P04LogValue_exact : logI q11EdgeS003G039082P04LogArgument = q11EdgeS003G039082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082P04LogArgument q11EdgeS003G039082P04LogK q11EdgeS003G039082P04LogPositive q11EdgeS003G039082P04LogValue q11EdgeS003G039082P04LogK_exact q11EdgeS003G039082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P04LogArgument = N3.frac (72123542968250871932910756741812439166247081) (28149506860782284146139968527831702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt7 : (0 : Int) * 28149506860782284146139968527831702025000000 < (72123542968250871932910756741812439166247081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72123542968250871932910756741812439166247080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P04LogPositive.lo = N3.frac (517238135165) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G039082P04LogPositive.hi = N3.frac (517238135169) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G039082P04LogValue.lo = N3.frac (517238135165) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G039082P04LogValue.hi = N3.frac (517238135169) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (517238135165 : Int) * 549755813888 = (517238135165 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G039082P04LogPositive.lo = q11EdgeS003G039082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (517238135169 : Int) * 549755813888 = (517238135169 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G039082P04LogPositive.hi = q11EdgeS003G039082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082P04AtanMagnitude : Rat := ((8006889081513725333491 : Rat) / 2830772015650000000000)
def q11EdgeS003G039082P04AtanReduced : Rat := ((2830772015650000000000 : Rat) / 8006889081513725333491)
def q11EdgeS003G039082P04AtanRatio : Rat := ((3316198981086274666509 : Rat) / 34858328341704901333964)
def q11EdgeS003G039082P04AtanDown : Rat := ((104600521975 : Rat) / 1099511627776)
def q11EdgeS003G039082P04AtanUp : Rat := ((13075065247 : Rat) / 137438953472)
def q11EdgeS003G039082P04AtanIndex : Nat := 1
theorem q11EdgeS003G039082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082P04AtanArgument = q11EdgeS003G039082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082P04AtanArgument = N3.frac (8006889081513725333491) (2830772015650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (0 : Int) * 2830772015650000000000 ≤ (8006889081513725333491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8006889081513725333491 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082P04AtanMagnitude = N3.frac (8006889081513725333491) (2830772015650000000000) := rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8006889081513725333491 : Int) * 2830772015650000000000 = (8006889081513725333491 : Int) * 2830772015650000000000 := rfl
  have hBridge11 : q11EdgeS003G039082P04AtanArgument = q11EdgeS003G039082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082P04AtanMagnitude = q11EdgeS003G039082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G039082P04AtanMagnitude = N3.frac (8006889081513725333491) (2830772015650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (1 : Int) * 2830772015650000000000 < (8006889081513725333491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5176117065863725333490 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8006889081513725333491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8006889081513725333491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2830772015650000000000 * (8006889081513725333491 : Int) = (2830772015650000000000 : Int) * 1 * (8006889081513725333491 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082P04AtanMagnitude) = N3.frac (2830772015650000000000) (8006889081513725333491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082P04AtanReduced = N3.frac (2830772015650000000000) (8006889081513725333491) := rfl
  have hInt14 : (8006889081513725333491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8006889081513725333491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2830772015650000000000 : Int) * 8006889081513725333491 = (2830772015650000000000 : Int) * 8006889081513725333491 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082P04AtanMagnitude) = q11EdgeS003G039082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082P04AtanIndex_exact : atIdx q11EdgeS003G039082P04AtanReduced = q11EdgeS003G039082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G039082P04AtanReduced = N3.frac (2830772015650000000000) (8006889081513725333491) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8006889081513725333491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8006889081513725333490 rfl
  have hInt12 : (1 : Int) * 8006889081513725333491 ≤ (2830772015650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14639287043686274666509 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8006889081513725333491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8006889081513725333490 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2830772015650000000000 : Int) * 8 < (3 : Int) * 8006889081513725333491 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1374491119341176000472 rfl
  have hBridge25 : q11EdgeS003G039082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G039082P04AtanIndex]
theorem q11EdgeS003G039082P04AtanRatio_exact : (q11EdgeS003G039082P04AtanReduced - (q11EdgeS003G039082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082P04AtanReduced * ((q11EdgeS003G039082P04AtanIndex : Rat) / 4)) = q11EdgeS003G039082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G039082P04AtanReduced = N3.frac (2830772015650000000000) (8006889081513725333491) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G039082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G039082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G039082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8006889081513725333491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32027556326054901333964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2830772015650000000000 : Int) * 4 - (1 : Int) * 8006889081513725333491) * (32027556326054901333964 : Int) = (3316198981086274666509 : Int) * 8006889081513725333491 * 4 := rfl
  have hBridge16 : (q11EdgeS003G039082P04AtanReduced - ((q11EdgeS003G039082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3316198981086274666509) (32027556326054901333964) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8006889081513725333491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8006889081513725333491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2830772015650000000000 : Int) * (1 : Int) * (8006889081513725333491 : Int) = (707693003912500000000 : Int) * 8006889081513725333491 * 4 := rfl
  have hBridge22 : (q11EdgeS003G039082P04AtanReduced * ((q11EdgeS003G039082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (707693003912500000000) (8006889081513725333491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8006889081513725333491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8006889081513725333491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8006889081513725333491 + (707693003912500000000 : Int) * 1) * (8006889081513725333491 : Int) = (8714582085426225333491 : Int) * 1 * 8006889081513725333491 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082P04AtanReduced * ((q11EdgeS003G039082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8714582085426225333491) (8006889081513725333491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32027556326054901333964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8006889081513725333491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34858328341704901333964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8714582085426225333491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3316198981086274666509 : Int) * 8006889081513725333491 * (34858328341704901333964 : Int) = (3316198981086274666509 : Int) * 32027556326054901333964 * (8714582085426225333491 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P04AtanReduced - ((q11EdgeS003G039082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P04AtanReduced * ((q11EdgeS003G039082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3316198981086274666509) (34858328341704901333964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082P04AtanRatio = N3.frac (3316198981086274666509) (34858328341704901333964) := rfl
  have hInt35 : (34858328341704901333964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34858328341704901333964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3316198981086274666509 : Int) * 34858328341704901333964 = (3316198981086274666509 : Int) * 34858328341704901333964 := rfl
  have hBridge38 : ((q11EdgeS003G039082P04AtanReduced - ((q11EdgeS003G039082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P04AtanReduced * ((q11EdgeS003G039082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082P04AtanDown_exact : rdn q11EdgeS003G039082P04AtanRatio = q11EdgeS003G039082P04AtanDown := by
  have hBridge1 : q11EdgeS003G039082P04AtanRatio = N3.frac (3316198981086274666509) (34858328341704901333964) := rfl
  have hInt2 : 0 < (34858328341704901333964 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (104600521975 : Int) * 34858328341704901333964 ≤ (3316198981086274666509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5013654316633945495084 rfl
  have hInt4 : (3316198981086274666509 : Int) * 1099511627776 < ((104600521975 : Int)+1) * 34858328341704901333964 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29844674025070955838879 rfl
  have hBridge5 : (rdn q11EdgeS003G039082P04AtanRatio) = N3.frac (104600521975) 1099511627776 := root129_rdn_cert (104600521975 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104600521975 : Int) * 1099511627776 = (104600521975 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082P04AtanRatio) = q11EdgeS003G039082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082P04AtanUp_exact : rup q11EdgeS003G039082P04AtanRatio = q11EdgeS003G039082P04AtanUp := by
  have hBridge1 : q11EdgeS003G039082P04AtanRatio = N3.frac (3316198981086274666509) (34858328341704901333964) := rfl
  have hInt2 : 0 < (34858328341704901333964 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((104600521976 : Int)-1) * 34858328341704901333964 < (3316198981086274666509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5013654316633945495083 rfl
  have hInt4 : (3316198981086274666509 : Int) * 1099511627776 ≤ (104600521976 : Int) * 34858328341704901333964 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29844674025070955838880 rfl
  have hBridge5 : (rup q11EdgeS003G039082P04AtanRatio) = N3.frac (104600521976) 1099511627776 := root129_rup_cert (104600521976 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P04AtanUp = N3.frac (13075065247) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104600521976 : Int) * 137438953472 = (13075065247 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082P04AtanRatio) = q11EdgeS003G039082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082P04AtanH0 : Rat := ((1784129728329120394342843416944355499440039236886346092800668987173123531438308604885120488492501805248524403528850906490193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G039082P04AtanH1 : Rat := ((490750852411379682903226622838625475222103763249395042217121636813027564018520794064130257727922431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G039082P04AtanH2 : Rat := ((1216564933331879512089564387435912046847086574244959565561343071820562507893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G039082P04AtanH3 : Rat := ((143677710834098429506897645432447487391544975843999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G039082P04AtanH4 : Rat := ((13199712592983938800662311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G039082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P04AtanP1 : Rat := ((10941269197442457900625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G039082P04AtanP2 : Rat := ((119711371650903126807350968090075482375390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G039082P04AtanP3 : Rat := ((1309794343227612660749851838204501464877473999984677649101806640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G039082P04AtanP4 : Rat := ((14330812502540652820264555024066789447017044542775156352978213468909307111230621337890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G039082P04AtanP5 : Rat := ((156797277408371310156756393001304797520380640998353833298687794930812790880537360740392108344955539703369140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G039082P04AtanP6 : Rat := ((1715561221551053199942475674870441735224967450667012448044829112358613355347223876454428994541620884788609866846790373325347900390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G039082P04AtanH6_exact : hsum (-q11EdgeS003G039082P04AtanDown ^ 2) 6 0 = q11EdgeS003G039082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104600521975 : Int) * (104600521975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10941269197442457900625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04AtanDown ^ 2) = (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) := pow_two q11EdgeS003G039082P04AtanDown
  have hBridge8 : (q11EdgeS003G039082P04AtanDown ^ 2) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P04AtanDown ^ 2)) = N3.frac (-10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082P04AtanH5_exact : hsum (-q11EdgeS003G039082P04AtanDown ^ 2) 5 1 = q11EdgeS003G039082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104600521975 : Int) * (104600521975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10941269197442457900625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04AtanDown ^ 2) = (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) := pow_two q11EdgeS003G039082P04AtanDown
  have hBridge8 : (q11EdgeS003G039082P04AtanDown ^ 2) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P04AtanDown ^ 2)) = N3.frac (-10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10941269197442457900625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH6)) = q11EdgeS003G039082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P04AtanDown ^ 2) 5 0 q11EdgeS003G039082P04AtanH6 q11EdgeS003G039082P04AtanH5 q11EdgeS003G039082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_54da44571587d603 : q11EdgeS003G039082P04AtanH4 = N3.frac (13199712592983938800662311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P04AtanH4_exact : hsum (-q11EdgeS003G039082P04AtanDown ^ 2) 4 2 = q11EdgeS003G039082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104600521975 : Int) * (104600521975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10941269197442457900625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04AtanDown ^ 2) = (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) := pow_two q11EdgeS003G039082P04AtanDown
  have hBridge8 : (q11EdgeS003G039082P04AtanDown ^ 2) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P04AtanDown ^ 2)) = N3.frac (-10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P04AtanH4 = N3.frac (13199712592983938800662311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_54da44571587d603
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10941269197442457900625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10941269197442457900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH5) = N3.frac (-10941269197442457900625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10941269197442457900625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13199712592983938800662311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH5)) = N3.frac (13199712592983938800662311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13199712592983938800662311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13199712592983938800662311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH5)) = q11EdgeS003G039082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P04AtanDown ^ 2) 4 1 q11EdgeS003G039082P04AtanH5 q11EdgeS003G039082P04AtanH4 q11EdgeS003G039082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b7a8f75df6af1f33 : q11EdgeS003G039082P04AtanH3 = N3.frac (143677710834098429506897645432447487391544975843999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P04AtanH3_exact : hsum (-q11EdgeS003G039082P04AtanDown ^ 2) 3 3 = q11EdgeS003G039082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104600521975 : Int) * (104600521975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10941269197442457900625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04AtanDown ^ 2) = (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) := pow_two q11EdgeS003G039082P04AtanDown
  have hBridge8 : (q11EdgeS003G039082P04AtanDown ^ 2) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P04AtanDown ^ 2)) = N3.frac (-10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P04AtanH3 = N3.frac (143677710834098429506897645432447487391544975843999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b7a8f75df6af1f33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P04AtanH4 = N3.frac (13199712592983938800662311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_54da44571587d603
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10941269197442457900625 : Int) * (13199712592983938800662311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-144421608808708485038164715209218793484620844375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH4) = N3.frac (-144421608808708485038164715209218793484620844375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-144421608808708485038164715209218793484620844375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143677710834098429506897645432447487391544975843999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH4)) = N3.frac (143677710834098429506897645432447487391544975843999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143677710834098429506897645432447487391544975843999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143677710834098429506897645432447487391544975843999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH4)) = q11EdgeS003G039082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P04AtanDown ^ 2) 3 2 q11EdgeS003G039082P04AtanH4 q11EdgeS003G039082P04AtanH3 q11EdgeS003G039082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4c63893e8ed0ef5f : q11EdgeS003G039082P04AtanH2 = N3.frac (1216564933331879512089564387435912046847086574244959565561343071820562507893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P04AtanH2_exact : hsum (-q11EdgeS003G039082P04AtanDown ^ 2) 2 4 = q11EdgeS003G039082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104600521975 : Int) * (104600521975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10941269197442457900625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04AtanDown ^ 2) = (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) := pow_two q11EdgeS003G039082P04AtanDown
  have hBridge8 : (q11EdgeS003G039082P04AtanDown ^ 2) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P04AtanDown ^ 2)) = N3.frac (-10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P04AtanH2 = N3.frac (1216564933331879512089564387435912046847086574244959565561343071820562507893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c63893e8ed0ef5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P04AtanH3 = N3.frac (143677710834098429506897645432447487391544975843999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b7a8f75df6af1f33
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10941269197442457900625 : Int) * (143677710834098429506897645432447487391544975843999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1572016511908165662332156115786096924271953257968874483386005135044599375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH3) = N3.frac (-1572016511908165662332156115786096924271953257968874483386005135044599375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1572016511908165662332156115786096924271953257968874483386005135044599375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216564933331879512089564387435912046847086574244959565561343071820562507893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH3)) = N3.frac (1216564933331879512089564387435912046847086574244959565561343071820562507893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216564933331879512089564387435912046847086574244959565561343071820562507893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216564933331879512089564387435912046847086574244959565561343071820562507893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH3)) = q11EdgeS003G039082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P04AtanDown ^ 2) 2 3 q11EdgeS003G039082P04AtanH3 q11EdgeS003G039082P04AtanH2 q11EdgeS003G039082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e0a6c408b6d8eb1c : q11EdgeS003G039082P04AtanH1 = N3.frac (490750852411379682903226622838625475222103763249395042217121636813027564018520794064130257727922431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P04AtanH1_exact : hsum (-q11EdgeS003G039082P04AtanDown ^ 2) 1 5 = q11EdgeS003G039082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104600521975 : Int) * (104600521975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10941269197442457900625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04AtanDown ^ 2) = (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) := pow_two q11EdgeS003G039082P04AtanDown
  have hBridge8 : (q11EdgeS003G039082P04AtanDown ^ 2) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P04AtanDown ^ 2)) = N3.frac (-10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P04AtanH1 = N3.frac (490750852411379682903226622838625475222103763249395042217121636813027564018520794064130257727922431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0a6c408b6d8eb1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P04AtanH2 = N3.frac (1216564933331879512089564387435912046847086574244959565561343071820562507893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c63893e8ed0ef5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10941269197442457900625 : Int) * (1216564933331879512089564387435912046847086574244959565561343071820562507893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2662152886350546130023391286541063251120981414991747640644974593905192636807172991173984354426625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH2) = N3.frac (-2662152886350546130023391286541063251120981414991747640644974593905192636807172991173984354426625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2662152886350546130023391286541063251120981414991747640644974593905192636807172991173984354426625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490750852411379682903226622838625475222103763249395042217121636813027564018520794064130257727922431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH2)) = N3.frac (490750852411379682903226622838625475222103763249395042217121636813027564018520794064130257727922431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490750852411379682903226622838625475222103763249395042217121636813027564018520794064130257727922431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490750852411379682903226622838625475222103763249395042217121636813027564018520794064130257727922431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH2)) = q11EdgeS003G039082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P04AtanDown ^ 2) 1 4 q11EdgeS003G039082P04AtanH2 q11EdgeS003G039082P04AtanH1 q11EdgeS003G039082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dc12e01f99e4ff8b : q11EdgeS003G039082P04AtanH0 = N3.frac (1784129728329120394342843416944355499440039236886346092800668987173123531438308604885120488492501805248524403528850906490193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P04AtanH0_exact : hsum (-q11EdgeS003G039082P04AtanDown ^ 2) 0 6 = q11EdgeS003G039082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104600521975 : Int) * (104600521975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10941269197442457900625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P04AtanDown ^ 2) = (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) := pow_two q11EdgeS003G039082P04AtanDown
  have hBridge8 : (q11EdgeS003G039082P04AtanDown ^ 2) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P04AtanDown ^ 2)) = N3.frac (-10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P04AtanH0 = N3.frac (1784129728329120394342843416944355499440039236886346092800668987173123531438308604885120488492501805248524403528850906490193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc12e01f99e4ff8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P04AtanH1 = N3.frac (490750852411379682903226622838625475222103763249395042217121636813027564018520794064130257727922431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0a6c408b6d8eb1c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10941269197442457900625 : Int) * (490750852411379682903226622838625475222103763249395042217121636813027564018520794064130257727922431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-5369437185107258288708569253731729470446877544305801590977946909545270619362342993223741330633711936556494648263106419375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH1) = N3.frac (-5369437185107258288708569253731729470446877544305801590977946909545270619362342993223741330633711936556494648263106419375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-5369437185107258288708569253731729470446877544305801590977946909545270619362342993223741330633711936556494648263106419375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1784129728329120394342843416944355499440039236886346092800668987173123531438308604885120488492501805248524403528850906490193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH1)) = N3.frac (1784129728329120394342843416944355499440039236886346092800668987173123531438308604885120488492501805248524403528850906490193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1784129728329120394342843416944355499440039236886346092800668987173123531438308604885120488492501805248524403528850906490193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1784129728329120394342843416944355499440039236886346092800668987173123531438308604885120488492501805248524403528850906490193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P04AtanDown ^ 2)) * q11EdgeS003G039082P04AtanH1)) = q11EdgeS003G039082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P04AtanDown ^ 2) 0 5 q11EdgeS003G039082P04AtanH1 q11EdgeS003G039082P04AtanH0 q11EdgeS003G039082P04AtanH1_exact hBridge33
theorem q11EdgeS003G039082P04AtanP0_exact : (q11EdgeS003G039082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G039082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_63680a5d767323fa : q11EdgeS003G039082P04AtanP1 = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P04AtanP1_exact : (q11EdgeS003G039082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G039082P04AtanP1 = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63680a5d767323fa
  have hBridge2 : q11EdgeS003G039082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104600521975 : Int) * (104600521975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10941269197442457900625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P04AtanDown ^ 2) = (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) := pow_two q11EdgeS003G039082P04AtanDown
  have hBridge10 : (q11EdgeS003G039082P04AtanDown ^ 2) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10941269197442457900625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10941269197442457900625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P04AtanP0 * (q11EdgeS003G039082P04AtanDown ^ 2)) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10941269197442457900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10941269197442457900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P04AtanP0 * (q11EdgeS003G039082P04AtanDown ^ 2)) = q11EdgeS003G039082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P04AtanDown ^ 2) 0 q11EdgeS003G039082P04AtanP0 q11EdgeS003G039082P04AtanP1 q11EdgeS003G039082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0a7ad301df945496 : q11EdgeS003G039082P04AtanP2 = N3.frac (119711371650903126807350968090075482375390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P04AtanP2_exact : (q11EdgeS003G039082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G039082P04AtanP2 = N3.frac (119711371650903126807350968090075482375390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0a7ad301df945496
  have hBridge2 : q11EdgeS003G039082P04AtanP1 = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63680a5d767323fa
  have hBridge3 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104600521975 : Int) * (104600521975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10941269197442457900625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P04AtanDown ^ 2) = (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) := pow_two q11EdgeS003G039082P04AtanDown
  have hBridge10 : (q11EdgeS003G039082P04AtanDown ^ 2) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10941269197442457900625 : Int) * (10941269197442457900625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (119711371650903126807350968090075482375390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P04AtanP1 * (q11EdgeS003G039082P04AtanDown ^ 2)) = N3.frac (119711371650903126807350968090075482375390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119711371650903126807350968090075482375390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (119711371650903126807350968090075482375390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P04AtanP1 * (q11EdgeS003G039082P04AtanDown ^ 2)) = q11EdgeS003G039082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P04AtanDown ^ 2) 1 q11EdgeS003G039082P04AtanP1 q11EdgeS003G039082P04AtanP2 q11EdgeS003G039082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_15f20c2330fd8906 : q11EdgeS003G039082P04AtanP3 = N3.frac (1309794343227612660749851838204501464877473999984677649101806640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P04AtanP3_exact : (q11EdgeS003G039082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G039082P04AtanP3 = N3.frac (1309794343227612660749851838204501464877473999984677649101806640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_15f20c2330fd8906
  have hBridge2 : q11EdgeS003G039082P04AtanP2 = N3.frac (119711371650903126807350968090075482375390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0a7ad301df945496
  have hBridge3 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104600521975 : Int) * (104600521975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10941269197442457900625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P04AtanDown ^ 2) = (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) := pow_two q11EdgeS003G039082P04AtanDown
  have hBridge10 : (q11EdgeS003G039082P04AtanDown ^ 2) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119711371650903126807350968090075482375390625 : Int) * (10941269197442457900625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1309794343227612660749851838204501464877473999984677649101806640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P04AtanP2 * (q11EdgeS003G039082P04AtanDown ^ 2)) = N3.frac (1309794343227612660749851838204501464877473999984677649101806640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1309794343227612660749851838204501464877473999984677649101806640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1309794343227612660749851838204501464877473999984677649101806640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P04AtanP2 * (q11EdgeS003G039082P04AtanDown ^ 2)) = q11EdgeS003G039082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P04AtanDown ^ 2) 2 q11EdgeS003G039082P04AtanP2 q11EdgeS003G039082P04AtanP3 q11EdgeS003G039082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_138e0c7f9c383b77 : q11EdgeS003G039082P04AtanP4 = N3.frac (14330812502540652820264555024066789447017044542775156352978213468909307111230621337890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P04AtanP4_exact : (q11EdgeS003G039082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G039082P04AtanP4 = N3.frac (14330812502540652820264555024066789447017044542775156352978213468909307111230621337890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_138e0c7f9c383b77
  have hBridge2 : q11EdgeS003G039082P04AtanP3 = N3.frac (1309794343227612660749851838204501464877473999984677649101806640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_15f20c2330fd8906
  have hBridge3 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104600521975 : Int) * (104600521975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10941269197442457900625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P04AtanDown ^ 2) = (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) := pow_two q11EdgeS003G039082P04AtanDown
  have hBridge10 : (q11EdgeS003G039082P04AtanDown ^ 2) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1309794343227612660749851838204501464877473999984677649101806640625 : Int) * (10941269197442457900625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14330812502540652820264555024066789447017044542775156352978213468909307111230621337890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P04AtanP3 * (q11EdgeS003G039082P04AtanDown ^ 2)) = N3.frac (14330812502540652820264555024066789447017044542775156352978213468909307111230621337890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14330812502540652820264555024066789447017044542775156352978213468909307111230621337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14330812502540652820264555024066789447017044542775156352978213468909307111230621337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P04AtanP3 * (q11EdgeS003G039082P04AtanDown ^ 2)) = q11EdgeS003G039082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P04AtanDown ^ 2) 3 q11EdgeS003G039082P04AtanP3 q11EdgeS003G039082P04AtanP4 q11EdgeS003G039082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_70e5375ddf7c3cd4 : q11EdgeS003G039082P04AtanP5 = N3.frac (156797277408371310156756393001304797520380640998353833298687794930812790880537360740392108344955539703369140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P04AtanP5_exact : (q11EdgeS003G039082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G039082P04AtanP5 = N3.frac (156797277408371310156756393001304797520380640998353833298687794930812790880537360740392108344955539703369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_70e5375ddf7c3cd4
  have hBridge2 : q11EdgeS003G039082P04AtanP4 = N3.frac (14330812502540652820264555024066789447017044542775156352978213468909307111230621337890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_138e0c7f9c383b77
  have hBridge3 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104600521975 : Int) * (104600521975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10941269197442457900625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P04AtanDown ^ 2) = (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) := pow_two q11EdgeS003G039082P04AtanDown
  have hBridge10 : (q11EdgeS003G039082P04AtanDown ^ 2) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14330812502540652820264555024066789447017044542775156352978213468909307111230621337890625 : Int) * (10941269197442457900625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (156797277408371310156756393001304797520380640998353833298687794930812790880537360740392108344955539703369140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P04AtanP4 * (q11EdgeS003G039082P04AtanDown ^ 2)) = N3.frac (156797277408371310156756393001304797520380640998353833298687794930812790880537360740392108344955539703369140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156797277408371310156756393001304797520380640998353833298687794930812790880537360740392108344955539703369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (156797277408371310156756393001304797520380640998353833298687794930812790880537360740392108344955539703369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P04AtanP4 * (q11EdgeS003G039082P04AtanDown ^ 2)) = q11EdgeS003G039082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P04AtanDown ^ 2) 4 q11EdgeS003G039082P04AtanP4 q11EdgeS003G039082P04AtanP5 q11EdgeS003G039082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_acf91931e6cd0f2c : q11EdgeS003G039082P04AtanP6 = N3.frac (1715561221551053199942475674870441735224967450667012448044829112358613355347223876454428994541620884788609866846790373325347900390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P04AtanP6_exact : (q11EdgeS003G039082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G039082P04AtanP6 = N3.frac (1715561221551053199942475674870441735224967450667012448044829112358613355347223876454428994541620884788609866846790373325347900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_acf91931e6cd0f2c
  have hBridge2 : q11EdgeS003G039082P04AtanP5 = N3.frac (156797277408371310156756393001304797520380640998353833298687794930812790880537360740392108344955539703369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_70e5375ddf7c3cd4
  have hBridge3 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104600521975 : Int) * (104600521975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10941269197442457900625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P04AtanDown ^ 2) = (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanDown) := pow_two q11EdgeS003G039082P04AtanDown
  have hBridge10 : (q11EdgeS003G039082P04AtanDown ^ 2) = N3.frac (10941269197442457900625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156797277408371310156756393001304797520380640998353833298687794930812790880537360740392108344955539703369140625 : Int) * (10941269197442457900625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1715561221551053199942475674870441735224967450667012448044829112358613355347223876454428994541620884788609866846790373325347900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P04AtanP5 * (q11EdgeS003G039082P04AtanDown ^ 2)) = N3.frac (1715561221551053199942475674870441735224967450667012448044829112358613355347223876454428994541620884788609866846790373325347900390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1715561221551053199942475674870441735224967450667012448044829112358613355347223876454428994541620884788609866846790373325347900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1715561221551053199942475674870441735224967450667012448044829112358613355347223876454428994541620884788609866846790373325347900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P04AtanP5 * (q11EdgeS003G039082P04AtanDown ^ 2)) = q11EdgeS003G039082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P04AtanDown ^ 2) 5 q11EdgeS003G039082P04AtanP5 q11EdgeS003G039082P04AtanP6 q11EdgeS003G039082P04AtanP5_exact hBridge19
def q11EdgeS003G039082P04AtanSeries : QI := ⟨((2932940731793085029494733065581879878713388711591308040511163602112819081215507543421898204483258748850492108983422659976395657632564156763051022173223398286525 : Rat) / (9009 * 2 ^ 520)), ((2932940731821457577943096311568778106272448698233857813064829853436584552271758925633099617678856808765580772518591810401303447893508133374480481273963293825859 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G039082P04AtanShifted : QI := ⟨((5010742570138908470839810437088480978111746550579264569997702920267360873579918768465779552621478866761225577724971019441723033718619798293627396007691858185987924738325159649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((5010742570152437556242398426946638560624283520213069865964827188771864366645507768936419721638711543881749413545115765511964128656072986074716173116184396058036054497577066783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G039082P04AtanPositive : QI := ⟨((18150630408308059373730570200918759896305149293718856691922955137900752787539193883672186226061175807604927412452737328898265086803659109332387598862430548085448865234568945377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18150630408321588459206883130743258334085058328299461589795878726887261207325920313980771568507932767387809698927292251347937027084375268812781471631477789722540586756452573471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G039082P04AtanValue : QI := ⟨((676732636015 : Rat) / 549755813888), ((42295789751 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_ff919038cc98f15e : q11EdgeS003G039082P04AtanSeries.lo = N3.frac (2932940731793085029494733065581879878713388711591308040511163602112819081215507543421898204483258748850492108983422659976395657632564156763051022173223398286525) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9fd56e4b1b34126f : q11EdgeS003G039082P04AtanSeries.hi = N3.frac (2932940731821457577943096311568778106272448698233857813064829853436584552271758925633099617678856808765580772518591810401303447893508133374480481273963293825859) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P04AtanSeries_exact : atser q11EdgeS003G039082P04AtanRatio = q11EdgeS003G039082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082P04AtanRatio q11EdgeS003G039082P04AtanDown q11EdgeS003G039082P04AtanUp q11EdgeS003G039082P04AtanH0 q11EdgeS003G039082P04AtanP6 q11EdgeS003G039082P04AtanSeries
    q11EdgeS003G039082P04AtanDown_exact q11EdgeS003G039082P04AtanUp_exact q11EdgeS003G039082P04AtanH0_exact q11EdgeS003G039082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P04AtanDown = N3.frac (104600521975) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082P04AtanUp = N3.frac (13075065247) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G039082P04AtanH0 = N3.frac (1784129728329120394342843416944355499440039236886346092800668987173123531438308604885120488492501805248524403528850906490193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc12e01f99e4ff8b
  have hBridge7 : q11EdgeS003G039082P04AtanP6 = N3.frac (1715561221551053199942475674870441735224967450667012448044829112358613355347223876454428994541620884788609866846790373325347900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_acf91931e6cd0f2c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (104600521975 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104600521975 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G039082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (104600521975 : Int) * (1784129728329120394342843416944355499440039236886346092800668987173123531438308604885120488492501805248524403528850906490193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (186620900854340937840879258518072144771389924392792475057451765687503301079602402582117638007082669702625447207643336790826103018491175 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanH0) = N3.frac (186620900854340937840879258518072144771389924392792475057451765687503301079602402582117638007082669702625447207643336790826103018491175) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (104600521975 : Int) * (1715561221551053199942475674870441735224967450667012448044829112358613355347223876454428994541620884788609866846790373325347900390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (179448599254308783824976995565188596003356339392154563979311693352386880356525774844316185129627970411449929606809520403236506879329681396484375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanP6) = N3.frac (179448599254308783824976995565188596003356339392154563979311693352386880356525774844316185129627970411449929606809520403236506879329681396484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (179448599254308783824976995565188596003356339392154563979311693352386880356525774844316185129627970411449929606809520403236506879329681396484375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (179448599254308783824976995565188596003356339392154563979311693352386880356525774844316185129627970411449929606809520403236506879329681396484375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanP6) / (13 : Rat)) = N3.frac (179448599254308783824976995565188596003356339392154563979311693352386880356525774844316185129627970411449929606809520403236506879329681396484375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((186620900854340937840879258518072144771389924392792475057451765687503301079602402582117638007082669702625447207643336790826103018491175 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (179448599254308783824976995565188596003356339392154563979311693352386880356525774844316185129627970411449929606809520403236506879329681396484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2932940731793085029494733065581879878713388711591308040511163602112819081215507543421898204483258748850492108983422659976395657632564156763051022173223398286525 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanH0) - ((q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanP6) / (13 : Rat))) = N3.frac (2932940731793085029494733065581879878713388711591308040511163602112819081215507543421898204483258748850492108983422659976395657632564156763051022173223398286525) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((186620900854340937840879258518072144771389924392792475057451765687503301079602402582117638007082669702625447207643336790826103018491175 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (179448599254308783824976995565188596003356339392154563979311693352386880356525774844316185129627970411449929606809520403236506879329681396484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2932940731793333745253299537556261296829242062985368692397561128338494407222493951638072349207192971083081773350412929578830695627843042561585773111638925630275 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanH0) + ((q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanP6) / (13 : Rat))) = N3.frac (2932940731793333745253299537556261296829242062985368692397561128338494407222493951638072349207192971083081773350412929578830695627843042561585773111638925630275) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13075065247 : Int) * 1099511627776 - (104600521975 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G039082P04AtanUp - q11EdgeS003G039082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2932940731793333745253299537556261296829242062985368692397561128338494407222493951638072349207192971083081773350412929578830695627843042561585773111638925630275 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2932940731821457577943096311568778106272448698233857813064829853436584552271758925633099617678856808765580772518591810401303447893508133374480481273963293825859 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanH0) + ((q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P04AtanUp - q11EdgeS003G039082P04AtanDown)) = N3.frac (2932940731821457577943096311568778106272448698233857813064829853436584552271758925633099617678856808765580772518591810401303447893508133374480481273963293825859) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G039082P04AtanSeries.lo = N3.frac (2932940731793085029494733065581879878713388711591308040511163602112819081215507543421898204483258748850492108983422659976395657632564156763051022173223398286525) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff919038cc98f15e
  have hBridge52 : q11EdgeS003G039082P04AtanSeries.hi = N3.frac (2932940731821457577943096311568778106272448698233857813064829853436584552271758925633099617678856808765580772518591810401303447893508133374480481273963293825859) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fd56e4b1b34126f
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2932940731793085029494733065581879878713388711591308040511163602112819081215507543421898204483258748850492108983422659976395657632564156763051022173223398286525 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2932940731793085029494733065581879878713388711591308040511163602112819081215507543421898204483258748850492108983422659976395657632564156763051022173223398286525 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanH0) - ((q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanP6) / (13 : Rat))) = q11EdgeS003G039082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2932940731821457577943096311568778106272448698233857813064829853436584552271758925633099617678856808765580772518591810401303447893508133374480481273963293825859 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2932940731821457577943096311568778106272448698233857813064829853436584552271758925633099617678856808765580772518591810401303447893508133374480481273963293825859 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanH0) + ((q11EdgeS003G039082P04AtanDown * q11EdgeS003G039082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P04AtanUp - q11EdgeS003G039082P04AtanDown)) = q11EdgeS003G039082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_32a551682b82db6f : q11EdgeS003G039082P04AtanShifted.lo = N3.frac (5010742570138908470839810437088480978111746550579264569997702920267360873579918768465779552621478866761225577724971019441723033718619798293627396007691858185987924738325159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b28a1942f8cb7af3 : q11EdgeS003G039082P04AtanShifted.hi = N3.frac (5010742570152437556242398426946638560624283520213069865964827188771864366645507768936419721638711543881749413545115765511964128656072986074716173116184396058036054497577066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P04AtanShifted_exact : atanS q11EdgeS003G039082P04AtanReduced = q11EdgeS003G039082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082P04AtanReduced q11EdgeS003G039082P04AtanRatio q11EdgeS003G039082P04AtanIndex q11EdgeS003G039082P04AtanSeries q11EdgeS003G039082P04AtanShifted
    q11EdgeS003G039082P04AtanIndex_exact q11EdgeS003G039082P04AtanRatio_exact q11EdgeS003G039082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G039082P04AtanSeries.lo = N3.frac (2932940731793085029494733065581879878713388711591308040511163602112819081215507543421898204483258748850492108983422659976395657632564156763051022173223398286525) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff919038cc98f15e
  have hBridge9 : q11EdgeS003G039082P04AtanSeries.hi = N3.frac (2932940731821457577943096311568778106272448698233857813064829853436584552271758925633099617678856808765580772518591810401303447893508133374480481273963293825859) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fd56e4b1b34126f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2932940731793085029494733065581879878713388711591308040511163602112819081215507543421898204483258748850492108983422659976395657632564156763051022173223398286525 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5010742570138908470839810437088480978111746550579264569997702920267360873579918768465779552621478866761225577724971019441723033718619798293627396007691858185987924738325159649 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G039082P04AtanSeries.lo) = N3.frac (5010742570138908470839810437088480978111746550579264569997702920267360873579918768465779552621478866761225577724971019441723033718619798293627396007691858185987924738325159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2932940731821457577943096311568778106272448698233857813064829853436584552271758925633099617678856808765580772518591810401303447893508133374480481273963293825859 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5010742570152437556242398426946638560624283520213069865964827188771864366645507768936419721638711543881749413545115765511964128656072986074716173116184396058036054497577066783 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G039082P04AtanSeries.hi) = N3.frac (5010742570152437556242398426946638560624283520213069865964827188771864366645507768936419721638711543881749413545115765511964128656072986074716173116184396058036054497577066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G039082P04AtanShifted.lo = N3.frac (5010742570138908470839810437088480978111746550579264569997702920267360873579918768465779552621478866761225577724971019441723033718619798293627396007691858185987924738325159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32a551682b82db6f
  have hBridge21 : q11EdgeS003G039082P04AtanShifted.hi = N3.frac (5010742570152437556242398426946638560624283520213069865964827188771864366645507768936419721638711543881749413545115765511964128656072986074716173116184396058036054497577066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b28a1942f8cb7af3
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5010742570138908470839810437088480978111746550579264569997702920267360873579918768465779552621478866761225577724971019441723033718619798293627396007691858185987924738325159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5010742570138908470839810437088480978111746550579264569997702920267360873579918768465779552621478866761225577724971019441723033718619798293627396007691858185987924738325159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G039082P04AtanSeries.lo) = q11EdgeS003G039082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (5010742570152437556242398426946638560624283520213069865964827188771864366645507768936419721638711543881749413545115765511964128656072986074716173116184396058036054497577066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5010742570152437556242398426946638560624283520213069865964827188771864366645507768936419721638711543881749413545115765511964128656072986074716173116184396058036054497577066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G039082P04AtanSeries.hi) = q11EdgeS003G039082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G039082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a3a62b78b977540f : q11EdgeS003G039082P04AtanPositive.lo = N3.frac (18150630408308059373730570200918759896305149293718856691922955137900752787539193883672186226061175807604927412452737328898265086803659109332387598862430548085448865234568945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05272fb3d57de6a4 : q11EdgeS003G039082P04AtanPositive.hi = N3.frac (18150630408321588459206883130743258334085058328299461589795878726887261207325920313980771568507932767387809698927292251347937027084375268812781471631477789722540586756452573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P04AtanPositive_exact : atanP q11EdgeS003G039082P04AtanMagnitude = q11EdgeS003G039082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082P04AtanMagnitude q11EdgeS003G039082P04AtanReduced q11EdgeS003G039082P04AtanShifted q11EdgeS003G039082P04AtanPositive
    q11EdgeS003G039082P04AtanReduced_exact q11EdgeS003G039082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P04AtanMagnitude = N3.frac (8006889081513725333491) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (1 : Int) * 2830772015650000000000 < (8006889081513725333491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5176117065863725333490 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082P04AtanShifted.lo = N3.frac (5010742570138908470839810437088480978111746550579264569997702920267360873579918768465779552621478866761225577724971019441723033718619798293627396007691858185987924738325159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32a551682b82db6f
  have hBridge24 : q11EdgeS003G039082P04AtanShifted.hi = N3.frac (5010742570152437556242398426946638560624283520213069865964827188771864366645507768936419721638711543881749413545115765511964128656072986074716173116184396058036054497577066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b28a1942f8cb7af3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5010742570152437556242398426946638560624283520213069865964827188771864366645507768936419721638711543881749413545115765511964128656072986074716173116184396058036054497577066783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18150630408308059373730570200918759896305149293718856691922955137900752787539193883672186226061175807604927412452737328898265086803659109332387598862430548085448865234568945377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P04AtanShifted.hi) = N3.frac (18150630408308059373730570200918759896305149293718856691922955137900752787539193883672186226061175807604927412452737328898265086803659109332387598862430548085448865234568945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5010742570138908470839810437088480978111746550579264569997702920267360873579918768465779552621478866761225577724971019441723033718619798293627396007691858185987924738325159649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18150630408321588459206883130743258334085058328299461589795878726887261207325920313980771568507932767387809698927292251347937027084375268812781471631477789722540586756452573471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P04AtanShifted.lo) = N3.frac (18150630408321588459206883130743258334085058328299461589795878726887261207325920313980771568507932767387809698927292251347937027084375268812781471631477789722540586756452573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082P04AtanPositive.lo = N3.frac (18150630408308059373730570200918759896305149293718856691922955137900752787539193883672186226061175807604927412452737328898265086803659109332387598862430548085448865234568945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3a62b78b977540f
  have hBridge46 : q11EdgeS003G039082P04AtanPositive.hi = N3.frac (18150630408321588459206883130743258334085058328299461589795878726887261207325920313980771568507932767387809698927292251347937027084375268812781471631477789722540586756452573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05272fb3d57de6a4
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18150630408308059373730570200918759896305149293718856691922955137900752787539193883672186226061175807604927412452737328898265086803659109332387598862430548085448865234568945377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18150630408308059373730570200918759896305149293718856691922955137900752787539193883672186226061175807604927412452737328898265086803659109332387598862430548085448865234568945377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P04AtanShifted.hi) = q11EdgeS003G039082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18150630408321588459206883130743258334085058328299461589795878726887261207325920313980771568507932767387809698927292251347937027084375268812781471631477789722540586756452573471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18150630408321588459206883130743258334085058328299461589795878726887261207325920313980771568507932767387809698927292251347937027084375268812781471631477789722540586756452573471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P04AtanShifted.lo) = q11EdgeS003G039082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082P04AtanValue_exact : atanI q11EdgeS003G039082P04AtanArgument = q11EdgeS003G039082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082P04AtanArgument q11EdgeS003G039082P04AtanMagnitude q11EdgeS003G039082P04AtanPositive q11EdgeS003G039082P04AtanValue
    q11EdgeS003G039082P04AtanMagnitude_exact q11EdgeS003G039082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P04AtanArgument = N3.frac (8006889081513725333491) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (0 : Int) * 2830772015650000000000 ≤ (8006889081513725333491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8006889081513725333491 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P04AtanPositive.lo = N3.frac (18150630408308059373730570200918759896305149293718856691922955137900752787539193883672186226061175807604927412452737328898265086803659109332387598862430548085448865234568945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3a62b78b977540f
  have hBridge10 : q11EdgeS003G039082P04AtanPositive.hi = N3.frac (18150630408321588459206883130743258334085058328299461589795878726887261207325920313980771568507932767387809698927292251347937027084375268812781471631477789722540586756452573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05272fb3d57de6a4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1353465272030 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18150630408308059373730570200918759896305149293718856691922955137900752787539193883672186226061175807604927412452737328898265086803659109332387598862430548085448865234568945377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11568932438836321976234930056106921794327080956981469927578654559666303015350054525009546658875221365777609398657198258272229804905815498065258250489172393672957197164899991552 rfl
  have hInt13 : (18150630408308059373730570200918759896305149293718856691922955137900752787539193883672186226061175807604927412452737328898265086803659109332387598862430548085448865234568945377 : Int) * 1099511627776 < ((1353465272030 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3176055554431849077239482933252998586832783139419515416648831407922731670554802007462143472006813910108559669995396081588789327205125254943460102037171798327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G039082P04AtanPositive.lo) = N3.frac (1353465272030) 1099511627776 := root129_rdn_cert (1353465272030 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1353465272032 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18150630408321588459206883130743258334085058328299461589795878726887261207325920313980771568507932767387809698927292251347937027084375268812781471631477789722540586756452573471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11699331239949620684850452392903839654096781599556939905975027334510372476439689853985987991127056432526071517756844413653697566109956150968313059004349990813317128443444330495 rfl
  have hInt17 : (18150630408321588459206883130743258334085058328299461589795878726887261207325920313980771568507932767387809698927292251347937027084375268812781471631477789722540586756452573471 : Int) * 1099511627776 ≤ (1353465272032 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3045656753318550368623960596456080727063082496844045438252458633078662209465166678485702139754978843360097550895749926207321566000984602040405293521994201186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G039082P04AtanPositive.hi) = N3.frac (1353465272032) 1099511627776 := root129_rup_cert (1353465272032 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082P04AtanValue.lo = N3.frac (676732636015) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G039082P04AtanValue.hi = N3.frac (42295789751) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1353465272030 : Int) * 549755813888 = (676732636015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082P04AtanPositive.lo) = q11EdgeS003G039082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1353465272032 : Int) * 34359738368 = (42295789751 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082P04AtanPositive.hi) = q11EdgeS003G039082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082P04 : EV := ⟨⟨((-19574740597 : Rat) / 137438953472), ((-4893685149 : Rat) / 34359738368)⟩, ⟨((517238135165 : Rat) / 1099511627776), ((517238135169 : Rat) / 1099511627776)⟩, ⟨((676732636015 : Rat) / 549755813888), ((42295789751 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G039082P04AtU_exact : edge q11EdgeS003G039082P04U q11EdgeS003G039082Y = q11EdgeS003G039082P04 := by
  refine q11Edge082_exact q11EdgeS003G039082P04U q11EdgeS003G039082Y q11EdgeS003G039082P04LogArgument q11EdgeS003G039082P04AtanArgument q11EdgeS003G039082P04LogValue q11EdgeS003G039082P04AtanValue q11EdgeS003G039082P04
    q11EdgeS003G039082P04LogArgument_exact q11EdgeS003G039082P04AtanArgument_exact q11EdgeS003G039082P04LogValue_exact q11EdgeS003G039082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P04U = N3.frac (8006889081513725333491) (5305610884788130045000) := rfl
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
  have hInt18 : (0 : Int) * 5305610884788130045000 ≤ (8006889081513725333491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8006889081513725333491 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082P04LogValue.lo = N3.frac (517238135165) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G039082P04LogValue.hi = N3.frac (517238135169) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (517238135165 : Int) * (1099511627776 : Int) = (517238135165 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P04LogValue.lo) = N3.frac (517238135165) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (517238135169 : Int) * (1099511627776 : Int) = (517238135169 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P04LogValue.hi) = N3.frac (517238135169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082P04AtanValue.lo = N3.frac (676732636015) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G039082P04AtanValue.hi = N3.frac (42295789751) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((517238135165 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-582273492611 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P04LogValue.lo) - (1 : Rat)) = N3.frac (-582273492611) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8006889081513725333491 : Int) * (-582273492611 : Int) * (5833580860279460462661122129920000 : Int) = (-4662199270441878724665555299335001 : Int) * 5305610884788130045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4662199270441878724665555299335001) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (676732636015 : Int) * (4557485047093328486454001664 : Int) = (2993243450169248958804296875 : Int) * 1061122176957626009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082P04AtanValue.lo) = N3.frac (2993243450169248958804296875) (4557485047093328486454001664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4662199270441878724665555299335001 : Int) * 4557485047093328486454001664 + (2993243450169248958804296875 : Int) * 5833580860279460462661122129920000) * (5833580860279460462661122129920000 : Int) = (-830847654225240057396055299335001 : Int) * 5833580860279460462661122129920000 * 4557485047093328486454001664 := rfl
  have hBridge57 : ((q11EdgeS003G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P04AtanValue.lo)) = N3.frac (-830847654225240057396055299335001) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((517238135169 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-582273492607 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P04LogValue.hi) - (1 : Rat)) = N3.frac (-582273492607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8006889081513725333491 : Int) * (-582273492607 : Int) * (5833580860279460462661122129920000 : Int) = (-4662199270409851168339500398001037 : Int) * 5305610884788130045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4662199270409851168339500398001037) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (284842815443333030403375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (42295789751 : Int) * (284842815443333030403375104 : Int) = (187077715635854502504921875 : Int) * 1061122176957626009 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082P04AtanValue.hi) = N3.frac (187077715635854502504921875) (284842815443333030403375104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (284842815443333030403375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4662199270409851168339500398001037 : Int) * 284842815443333030403375104 + (187077715635854502504921875 : Int) * 5833580860279460462661122129920000) * (5833580860279460462661122129920000 : Int) = (-830847654187550957038700398001037 : Int) * 5833580860279460462661122129920000 * 284842815443333030403375104 := rfl
  have hBridge77 : ((q11EdgeS003G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P04AtanValue.hi)) = N3.frac (-830847654187550957038700398001037) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5833580860279460462661122129920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-156597924776 : Int) * 5833580860279460462661122129920000 ≤ (-830847654225240057396055299335001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1691416217776129987823179057332224 rfl
  have hInt80 : (-830847654225240057396055299335001 : Int) * 1099511627776 < ((-156597924776 : Int)+1) * 5833580860279460462661122129920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4142164642503330474837943072587775 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P04AtanValue.lo))) = N3.frac (-156597924776) 1099511627776 := root129_rdn_cert (-156597924776 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5833580860279460462661122129920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-156597924768 : Int)-1) * 5833580860279460462661122129920000 < (-830847654187550957038700398001037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2295954279148217608633955582476287 rfl
  have hInt84 : (-830847654187550957038700398001037 : Int) * 1099511627776 ≤ (-156597924768 : Int) * 5833580860279460462661122129920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3537626581131242854027166547443712 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P04AtanValue.hi))) = N3.frac (-156597924768) 1099511627776 := root129_rup_cert (-156597924768 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082P04.g.lo = N3.frac (-19574740597) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-156597924776 : Int) * 137438953472 = (-19574740597 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P04AtanValue.lo))) = q11EdgeS003G039082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082P04.g.hi = N3.frac (-4893685149) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-156597924768 : Int) * 34359738368 = (-4893685149 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P04AtanValue.hi))) = q11EdgeS003G039082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082P04.l.lo = N3.frac (517238135165) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (517238135165 : Int) * 1099511627776 = (517238135165 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P04LogValue.lo) = q11EdgeS003G039082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082P04.l.hi = N3.frac (517238135169) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (517238135169 : Int) * 1099511627776 = (517238135169 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P04LogValue.hi) = q11EdgeS003G039082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082P04.a.lo = N3.frac (676732636015) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (676732636015 : Int) * 549755813888 = (676732636015 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G039082P04AtanValue.lo = q11EdgeS003G039082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082P04.a.hi = N3.frac (42295789751) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (42295789751 : Int) * 34359738368 = (42295789751 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G039082P04AtanValue.hi = q11EdgeS003G039082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082P04_exact : edge (q11EdgeS003G039082X - pinnedEdge 4) q11EdgeS003G039082Y = q11EdgeS003G039082P04 := by
  rw [q11EdgeS003G039082P04U_exact]
  exact q11EdgeS003G039082P04AtU_exact

end Li2Lean.P0.Q11Data
end
