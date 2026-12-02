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
def q11EdgeS003G039082F00U : Rat := ((14638902687498887889741 : Rat) / 5305610884788130045000)
def q11EdgeS003G039082F00LogArgument : Rat := ((222310742098649326353453958394664228173047081 : Rat) / 28149506860782284146139968527831702025000000)
def q11EdgeS003G039082F00AtanArgument : Rat := ((14638902687498887889741 : Rat) / 2830772015650000000000)
theorem q11EdgeS003G039082F00U_exact : q11EdgeS003G039082X + frequencyEdge 0 = q11EdgeS003G039082F00U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 2 + (1 : Int) * 5305610884788130045000) * (5305610884788130045000 : Int) = (14638902687498887889741 : Int) * 5305610884788130045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G039082X + frequencyEdge 0) = N3.frac (14638902687498887889741) (5305610884788130045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082F00U = N3.frac (14638902687498887889741) (5305610884788130045000) := rfl
  have hInt9 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14638902687498887889741 : Int) * 5305610884788130045000 = (14638902687498887889741 : Int) * 5305610884788130045000 := rfl
  have hBridge12 : (q11EdgeS003G039082X + frequencyEdge 0) = q11EdgeS003G039082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082F00LogArgument_exact : q11EdgeS003G039082F00U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082F00LogArgument := by
  have hBridge1 : q11EdgeS003G039082F00U = N3.frac (14638902687498887889741) (5305610884788130045000) := rfl
  have hInt2 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14638902687498887889741 : Int) * (14638902687498887889741 : Int) * (28149506860782284146139968527831702025000000 : Int) = (214297471894062162508531458394664228173047081 : Int) * 5305610884788130045000 * 5305610884788130045000 := rfl
  have hBridge6 : (q11EdgeS003G039082F00U * q11EdgeS003G039082F00U) = N3.frac (214297471894062162508531458394664228173047081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00U ^ 2) = (q11EdgeS003G039082F00U * q11EdgeS003G039082F00U) := pow_two q11EdgeS003G039082F00U
  have hBridge8 : (q11EdgeS003G039082F00U ^ 2) = N3.frac (214297471894062162508531458394664228173047081) (28149506860782284146139968527831702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((214297471894062162508531458394664228173047081 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 28149506860782284146139968527831702025000000) * (28149506860782284146139968527831702025000000 : Int) = (222310742098649326353453958394664228173047081 : Int) * 28149506860782284146139968527831702025000000 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082F00U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (222310742098649326353453958394664228173047081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082F00LogArgument = N3.frac (222310742098649326353453958394664228173047081) (28149506860782284146139968527831702025000000) := rfl
  have hInt23 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (222310742098649326353453958394664228173047081 : Int) * 28149506860782284146139968527831702025000000 = (222310742098649326353453958394664228173047081 : Int) * 28149506860782284146139968527831702025000000 := rfl
  have hBridge26 : ((q11EdgeS003G039082F00U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082F00AtanArgument_exact : q11EdgeS003G039082F00U / q11EdgeS003G039082Y = q11EdgeS003G039082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G039082F00U = N3.frac (14638902687498887889741) (5305610884788130045000) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14638902687498887889741 : Int) * 1061122176957626009 * (2830772015650000000000 : Int) = (14638902687498887889741 : Int) * 5305610884788130045000 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082F00U / q11EdgeS003G039082Y) = N3.frac (14638902687498887889741) (2830772015650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082F00AtanArgument = N3.frac (14638902687498887889741) (2830772015650000000000) := rfl
  have hInt10 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14638902687498887889741 : Int) * 2830772015650000000000 = (14638902687498887889741 : Int) * 2830772015650000000000 := rfl
  have hBridge13 : (q11EdgeS003G039082F00U / q11EdgeS003G039082Y) = q11EdgeS003G039082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082F00LogK : Int := 3
def q11EdgeS003G039082F00LogDown : Rat := ((542712096001 : Rat) / 549755813888)
def q11EdgeS003G039082F00LogUp : Rat := ((1085424192003 : Rat) / 1099511627776)
def q11EdgeS003G039082F00LogY : Rat := ((-7043717887 : Rat) / 1092467909889)
theorem q11EdgeS003G039082F00LogK_exact : logRed q11EdgeS003G039082F00LogArgument = q11EdgeS003G039082F00LogK := by
  have hBridge1 : q11EdgeS003G039082F00LogArgument = N3.frac (222310742098649326353453958394664228173047081) (28149506860782284146139968527831702025000000) := rfl
  have hInt2 : (28149506860782284146139968527831702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13225278299246450527583361924064043995272679 : Int) * 222310742098649326353453958394664228173047081 + (104446640849072916990246674255782102514573396 : Int) * 28149506860782284146139968527831702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082F00LogArgument.num = (222310742098649326353453958394664228173047081 : Int) ∧ q11EdgeS003G039082F00LogArgument.den = (28149506860782284146139968527831702025000000 : Nat) := N3.canonical hInt2 (-13225278299246450527583361924064043995272679) (104446640849072916990246674255782102514573396) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 222310742098649326353453958394664228173047081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (222310742098649326353453958394664228173047081 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 222310742098649326353453958394664228173047081 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28149506860782284146139968527831702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28149506860782284146139968527831702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28149506860782284146139968527831702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (225196054886258273169119748222653616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (222310742098649326353453958394664228173047081 : Int) * 1 * (225196054886258273169119748222653616200000000 : Int) = (222310742098649326353453958394664228173047081 : Int) * 28149506860782284146139968527831702025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082F00LogArgument / pow2z (3 : Int)) = N3.frac (222310742098649326353453958394664228173047081) (225196054886258273169119748222653616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (225196054886258273169119748222653616200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225196054886258273169119748222653616199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (222310742098649326353453958394664228173047081 : Int) * 3 ≤ (4 : Int) * 225196054886258273169119748222653616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233851993249085113616117117706621780280858757 rfl
  have hBridge42 : (q11EdgeS003G039082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (225196054886258273169119748222653616200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225196054886258273169119748222653616199999999 rfl
  have hInt45 : (2 : Int) * 225196054886258273169119748222653616200000000 ≤ (222310742098649326353453958394664228173047081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216540116523431432722122378738685452119141243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G039082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G039082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 222310742098649326353453958394664228173047081 : Int) - (Nat.log2 28149506860782284146139968527831702025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G039082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G039082F00LogDown_exact : rdn (q11EdgeS003G039082F00LogArgument / pow2z q11EdgeS003G039082F00LogK) = q11EdgeS003G039082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G039082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G039082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F00LogArgument = N3.frac (222310742098649326353453958394664228173047081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225196054886258273169119748222653616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222310742098649326353453958394664228173047081 : Int) * 1 * (225196054886258273169119748222653616200000000 : Int) = (222310742098649326353453958394664228173047081 : Int) * 28149506860782284146139968527831702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F00LogArgument / pow2z q11EdgeS003G039082F00LogK) = N3.frac (222310742098649326353453958394664228173047081) (225196054886258273169119748222653616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (225196054886258273169119748222653616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085424192002 : Int) * 225196054886258273169119748222653616200000000 ≤ (222310742098649326353453958394664228173047081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21521022212417502232368395297257007795321856 rfl
  have hInt18 : (222310742098649326353453958394664228173047081 : Int) * 1099511627776 < ((1085424192002 : Int)+1) * 225196054886258273169119748222653616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203675032673840770936751352925396608404678143 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082F00LogArgument / pow2z q11EdgeS003G039082F00LogK)) = N3.frac (1085424192002) 1099511627776 := root129_rdn_cert (1085424192002 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082F00LogDown = N3.frac (542712096001) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085424192002 : Int) * 549755813888 = (542712096001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082F00LogArgument / pow2z q11EdgeS003G039082F00LogK)) = q11EdgeS003G039082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082F00LogUp_exact : rup (q11EdgeS003G039082F00LogArgument / pow2z q11EdgeS003G039082F00LogK) = q11EdgeS003G039082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G039082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G039082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F00LogArgument = N3.frac (222310742098649326353453958394664228173047081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225196054886258273169119748222653616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222310742098649326353453958394664228173047081 : Int) * 1 * (225196054886258273169119748222653616200000000 : Int) = (222310742098649326353453958394664228173047081 : Int) * 28149506860782284146139968527831702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F00LogArgument / pow2z q11EdgeS003G039082F00LogK) = N3.frac (222310742098649326353453958394664228173047081) (225196054886258273169119748222653616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (225196054886258273169119748222653616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085424192003 : Int)-1) * 225196054886258273169119748222653616200000000 < (222310742098649326353453958394664228173047081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21521022212417502232368395297257007795321855 rfl
  have hInt18 : (222310742098649326353453958394664228173047081 : Int) * 1099511627776 ≤ (1085424192003 : Int) * 225196054886258273169119748222653616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203675032673840770936751352925396608404678144 rfl
  have hBridge19 : (rup (q11EdgeS003G039082F00LogArgument / pow2z q11EdgeS003G039082F00LogK)) = N3.frac (1085424192003) 1099511627776 := root129_rup_cert (1085424192003 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082F00LogUp = N3.frac (1085424192003) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085424192003 : Int) * 1099511627776 = (1085424192003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082F00LogArgument / pow2z q11EdgeS003G039082F00LogK)) = q11EdgeS003G039082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082F00LogY_exact : logCoordinate q11EdgeS003G039082F00LogDown = q11EdgeS003G039082F00LogY := by
  have hBridge1 : q11EdgeS003G039082F00LogDown = N3.frac (542712096001) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((542712096001 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-7043717887 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082F00LogDown - (1 : Rat)) = N3.frac (-7043717887) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((542712096001 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1092467909889 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082F00LogDown + (1 : Rat)) = N3.frac (1092467909889) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7043717887 : Int) * 549755813888 * (1092467909889 : Int) = (-7043717887 : Int) * 549755813888 * (1092467909889 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082F00LogDown - (1 : Rat)) / (q11EdgeS003G039082F00LogDown + (1 : Rat))) = N3.frac (-7043717887) (1092467909889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082F00LogDown = ((q11EdgeS003G039082F00LogDown - (1 : Rat)) / (q11EdgeS003G039082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082F00LogDown = N3.frac (-7043717887) (1092467909889) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hInt23 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7043717887 : Int) * 1092467909889 = (-7043717887 : Int) * 1092467909889 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082F00LogDown = q11EdgeS003G039082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082F00LogH0 : Rat := ((932295603915598542028056766778117771251516141342463354705349711604938758949722017013626309177724130791693792932285078104332 : Rat) / 932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385)
def q11EdgeS003G039082F00LogH1 : Rat := ((260387311991947932681938250038305236554576182066782606930670871477108631609999338257102979800647563 : Rat) / 781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185)
def q11EdgeS003G039082F00LogH2 : Rat := ((130904855105626138972175251734649731881380663927238769176814629484485682272 : Rat) / 654504840489942281384915819913972814549348538074465294350585058716475481985)
def q11EdgeS003G039082F00LogH3 : Rat := ((15669007298420464749702962193200750376247548875575 : Rat) / 109679504733094801485181228029732763929269756462157)
def q11EdgeS003G039082F00LogH4 : Rat := ((1458754889018298584179828 : Rat) / 13128347475509642463915531)
def q11EdgeS003G039082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082F00LogP1 : Rat := ((49613961671643744769 : Rat) / 1193486134137240223992321)
def q11EdgeS003G039082F00LogP2 : Rat := ((2461545192755334568831559905325614863361 : Rat) / 1424409152377854564742613351035490440639866967041)
def q11EdgeS003G039082F00LogP3 : Rat := ((122127008846382083020283667723495631736464056046228293508609 : Rat) / 1700012572701148782817963168607721596232074124868741024287233918744092161)
def q11EdgeS003G039082F00LogP4 : Rat := ((6059204735976897217087968996500443431101993301071465480888147320651602700216321 : Rat) / 2028941433377798104431484035321512305415541454915815697267894806801859049594930911590248180295681)
def q11EdgeS003G039082F00LogP5 : Rat := ((300621151531400034623194213715960370979529364696010771693621922203495777425023488412362922812174849 : Rat) / 2421513467712939197874529996410635318439840729450963601349420639892091183668572055032345044730957675596524130896053465601)
def q11EdgeS003G039082F00LogP6 : Rat := ((14915006289764287564512325758427740487884028166276230428015440012815005746457687790596633855312365236926101007557114881 : Rat) / 2890042747341978675757679563779276183190260695010728294773111327348205325366339728042357334783396142738895002355738087872113466067906740061649921)
theorem q11EdgeS003G039082F00LogH6_exact : hsum (q11EdgeS003G039082F00LogY ^ 2) 6 0 = q11EdgeS003G039082F00LogH6 := by
  have hBridge1 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hInt2 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7043717887 : Int) * (-7043717887 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1092467909889 * 1092467909889 := rfl
  have hBridge6 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00LogY ^ 2) = (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) := pow_two q11EdgeS003G039082F00LogY
  have hBridge8 : (q11EdgeS003G039082F00LogY ^ 2) = N3.frac (49613961671643744769) (1193486134137240223992321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082F00LogH5_exact : hsum (q11EdgeS003G039082F00LogY ^ 2) 5 1 = q11EdgeS003G039082F00LogH5 := by
  have hBridge1 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hInt2 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7043717887 : Int) * (-7043717887 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1092467909889 * 1092467909889 := rfl
  have hBridge6 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00LogY ^ 2) = (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) := pow_two q11EdgeS003G039082F00LogY
  have hBridge8 : (q11EdgeS003G039082F00LogY ^ 2) = N3.frac (49613961671643744769) (1193486134137240223992321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49613961671643744769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1193486134137240223992321 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH6)) = q11EdgeS003G039082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F00LogY ^ 2) 5 0 q11EdgeS003G039082F00LogH6 q11EdgeS003G039082F00LogH5 q11EdgeS003G039082F00LogH6_exact hBridge32
theorem q11EdgeS003G039082F00LogH4_exact : hsum (q11EdgeS003G039082F00LogY ^ 2) 4 2 = q11EdgeS003G039082F00LogH4 := by
  have hBridge1 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hInt2 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7043717887 : Int) * (-7043717887 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1092467909889 * 1092467909889 := rfl
  have hBridge6 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00LogY ^ 2) = (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) := pow_two q11EdgeS003G039082F00LogY
  have hBridge8 : (q11EdgeS003G039082F00LogY ^ 2) = N3.frac (49613961671643744769) (1193486134137240223992321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F00LogH4 = N3.frac (1458754889018298584179828) (13128347475509642463915531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13128347475509642463915531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49613961671643744769 : Int) * (1 : Int) * (13128347475509642463915531 : Int) = (49613961671643744769 : Int) * 1193486134137240223992321 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH5) = N3.frac (49613961671643744769) (13128347475509642463915531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13128347475509642463915531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13128347475509642463915531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13128347475509642463915531 + (49613961671643744769 : Int) * 9) * (13128347475509642463915531 : Int) = (1458754889018298584179828 : Int) * 9 * 13128347475509642463915531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH5)) = N3.frac (1458754889018298584179828) (13128347475509642463915531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13128347475509642463915531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13128347475509642463915531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1458754889018298584179828 : Int) * 13128347475509642463915531 = (1458754889018298584179828 : Int) * 13128347475509642463915531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH5)) = q11EdgeS003G039082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F00LogY ^ 2) 4 1 q11EdgeS003G039082F00LogH5 q11EdgeS003G039082F00LogH4 q11EdgeS003G039082F00LogH5_exact hBridge32
theorem q11EdgeS003G039082F00LogH3_exact : hsum (q11EdgeS003G039082F00LogY ^ 2) 3 3 = q11EdgeS003G039082F00LogH3 := by
  have hBridge1 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hInt2 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7043717887 : Int) * (-7043717887 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1092467909889 * 1092467909889 := rfl
  have hBridge6 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00LogY ^ 2) = (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) := pow_two q11EdgeS003G039082F00LogY
  have hBridge8 : (q11EdgeS003G039082F00LogY ^ 2) = N3.frac (49613961671643744769) (1193486134137240223992321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F00LogH3 = N3.frac (15669007298420464749702962193200750376247548875575) (109679504733094801485181228029732763929269756462157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F00LogH4 = N3.frac (1458754889018298584179828) (13128347475509642463915531) := rfl
  have hInt19 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13128347475509642463915531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15668500676156400212168746861390394847038536637451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49613961671643744769 : Int) * (1458754889018298584179828 : Int) * (15668500676156400212168746861390394847038536637451 : Int) = (72374609152076790602190258622218458430319732 : Int) * 1193486134137240223992321 * 13128347475509642463915531 := rfl
  have hBridge23 : ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH4) = N3.frac (72374609152076790602190258622218458430319732) (15668500676156400212168746861390394847038536637451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15668500676156400212168746861390394847038536637451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109679504733094801485181228029732763929269756462157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15668500676156400212168746861390394847038536637451 + (72374609152076790602190258622218458430319732 : Int) * 7) * (109679504733094801485181228029732763929269756462157 : Int) = (15669007298420464749702962193200750376247548875575 : Int) * 7 * 15668500676156400212168746861390394847038536637451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH4)) = N3.frac (15669007298420464749702962193200750376247548875575) (109679504733094801485181228029732763929269756462157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109679504733094801485181228029732763929269756462157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109679504733094801485181228029732763929269756462157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15669007298420464749702962193200750376247548875575 : Int) * 109679504733094801485181228029732763929269756462157 = (15669007298420464749702962193200750376247548875575 : Int) * 109679504733094801485181228029732763929269756462157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH4)) = q11EdgeS003G039082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F00LogY ^ 2) 3 2 q11EdgeS003G039082F00LogH4 q11EdgeS003G039082F00LogH3 q11EdgeS003G039082F00LogH4_exact hBridge32
theorem q11EdgeS003G039082F00LogH2_exact : hsum (q11EdgeS003G039082F00LogY ^ 2) 2 4 = q11EdgeS003G039082F00LogH2 := by
  have hBridge1 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hInt2 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7043717887 : Int) * (-7043717887 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1092467909889 * 1092467909889 := rfl
  have hBridge6 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00LogY ^ 2) = (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) := pow_two q11EdgeS003G039082F00LogY
  have hBridge8 : (q11EdgeS003G039082F00LogY ^ 2) = N3.frac (49613961671643744769) (1193486134137240223992321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F00LogH2 = N3.frac (130904855105626138972175251734649731881380663927238769176814629484485682272) (654504840489942281384915819913972814549348538074465294350585058716475481985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F00LogH3 = N3.frac (15669007298420464749702962193200750376247548875575) (109679504733094801485181228029732763929269756462157) := rfl
  have hInt19 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109679504733094801485181228029732763929269756462157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130900968097988456276983163982794562909869707614893058870117011743295096397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49613961671643744769 : Int) * (15669007298420464749702962193200750376247548875575 : Int) * (130900968097988456276983163982794562909869707614893058870117011743295096397 : Int) = (777401527536539038417550371033794302191262469142061339523548238117175 : Int) * 1193486134137240223992321 * 109679504733094801485181228029732763929269756462157 := rfl
  have hBridge23 : ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH3) = N3.frac (777401527536539038417550371033794302191262469142061339523548238117175) (130900968097988456276983163982794562909869707614893058870117011743295096397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130900968097988456276983163982794562909869707614893058870117011743295096397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (654504840489942281384915819913972814549348538074465294350585058716475481985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130900968097988456276983163982794562909869707614893058870117011743295096397 + (777401527536539038417550371033794302191262469142061339523548238117175 : Int) * 5) * (654504840489942281384915819913972814549348538074465294350585058716475481985 : Int) = (130904855105626138972175251734649731881380663927238769176814629484485682272 : Int) * 5 * 130900968097988456276983163982794562909869707614893058870117011743295096397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH3)) = N3.frac (130904855105626138972175251734649731881380663927238769176814629484485682272) (654504840489942281384915819913972814549348538074465294350585058716475481985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (654504840489942281384915819913972814549348538074465294350585058716475481985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (654504840489942281384915819913972814549348538074465294350585058716475481985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130904855105626138972175251734649731881380663927238769176814629484485682272 : Int) * 654504840489942281384915819913972814549348538074465294350585058716475481985 = (130904855105626138972175251734649731881380663927238769176814629484485682272 : Int) * 654504840489942281384915819913972814549348538074465294350585058716475481985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH3)) = q11EdgeS003G039082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F00LogY ^ 2) 2 3 q11EdgeS003G039082F00LogH3 q11EdgeS003G039082F00LogH2 q11EdgeS003G039082F00LogH3_exact hBridge32
theorem q11EdgeS003G039082F00LogH1_exact : hsum (q11EdgeS003G039082F00LogY ^ 2) 1 5 = q11EdgeS003G039082F00LogH1 := by
  have hBridge1 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hInt2 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7043717887 : Int) * (-7043717887 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1092467909889 * 1092467909889 := rfl
  have hBridge6 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00LogY ^ 2) = (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) := pow_two q11EdgeS003G039082F00LogY
  have hBridge8 : (q11EdgeS003G039082F00LogY ^ 2) = N3.frac (49613961671643744769) (1193486134137240223992321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F00LogH1 = N3.frac (260387311991947932681938250038305236554576182066782606930670871477108631609999338257102979800647563) (781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F00LogH2 = N3.frac (130904855105626138972175251734649731881380663927238769176814629484485682272) (654504840489942281384915819913972814549348538074465294350585058716475481985) := rfl
  have hInt19 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (654504840489942281384915819913972814549348538074465294350585058716475481985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49613961671643744769 : Int) * (130904855105626138972175251734649731881380663927238769176814629484485682272 : Int) * (781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185 : Int) = (6494708463842613231132172044490692915028685919592447957704604203386911983204603021129996035168 : Int) * 1193486134137240223992321 * 654504840489942281384915819913972814549348538074465294350585058716475481985 := rfl
  have hBridge23 : ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH2) = N3.frac (6494708463842613231132172044490692915028685919592447957704604203386911983204603021129996035168) (781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185 + (6494708463842613231132172044490692915028685919592447957704604203386911983204603021129996035168 : Int) * 3) * (781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185 : Int) = (260387311991947932681938250038305236554576182066782606930670871477108631609999338257102979800647563 : Int) * 3 * 781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH2)) = N3.frac (260387311991947932681938250038305236554576182066782606930670871477108631609999338257102979800647563) (781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (260387311991947932681938250038305236554576182066782606930670871477108631609999338257102979800647563 : Int) * 781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185 = (260387311991947932681938250038305236554576182066782606930670871477108631609999338257102979800647563 : Int) * 781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH2)) = q11EdgeS003G039082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F00LogY ^ 2) 1 4 q11EdgeS003G039082F00LogH2 q11EdgeS003G039082F00LogH1 q11EdgeS003G039082F00LogH2_exact hBridge32
theorem q11EdgeS003G039082F00LogH0_exact : hsum (q11EdgeS003G039082F00LogY ^ 2) 0 6 = q11EdgeS003G039082F00LogH0 := by
  have hBridge1 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hInt2 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7043717887 : Int) * (-7043717887 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1092467909889 * 1092467909889 := rfl
  have hBridge6 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00LogY ^ 2) = (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) := pow_two q11EdgeS003G039082F00LogY
  have hBridge8 : (q11EdgeS003G039082F00LogY ^ 2) = N3.frac (49613961671643744769) (1193486134137240223992321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F00LogH0 = N3.frac (932295603915598542028056766778117771251516141342463354705349711604938758949722017013626309177724130791693792932285078104332) (932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F00LogH1 = N3.frac (260387311991947932681938250038305236554576182066782606930670871477108631609999338257102979800647563) (781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185) := rfl
  have hInt19 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49613961671643744769 : Int) * (260387311991947932681938250038305236554576182066782606930670871477108631609999338257102979800647563 : Int) * (932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385 : Int) = (12918846116950846362718160023173652177460503842368185822765246483653237321775826173466956305425687032002537304493847947 : Int) * 1193486134137240223992321 * 781142451850452270206121353598782237584983460142589043448139500618715734094048400962245549413837185 := rfl
  have hBridge23 : ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH1) = N3.frac (12918846116950846362718160023173652177460503842368185822765246483653237321775826173466956305425687032002537304493847947) (932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385 + (12918846116950846362718160023173652177460503842368185822765246483653237321775826173466956305425687032002537304493847947 : Int) * 1) * (932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385 : Int) = (932295603915598542028056766778117771251516141342463354705349711604938758949722017013626309177724130791693792932285078104332 : Int) * 1 * 932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH1)) = N3.frac (932295603915598542028056766778117771251516141342463354705349711604938758949722017013626309177724130791693792932285078104332) (932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (932295603915598542028056766778117771251516141342463354705349711604938758949722017013626309177724130791693792932285078104332 : Int) * 932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385 = (932295603915598542028056766778117771251516141342463354705349711604938758949722017013626309177724130791693792932285078104332 : Int) * 932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082F00LogY ^ 2) * q11EdgeS003G039082F00LogH1)) = q11EdgeS003G039082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F00LogY ^ 2) 0 5 q11EdgeS003G039082F00LogH1 q11EdgeS003G039082F00LogH0 q11EdgeS003G039082F00LogH1_exact hBridge32
theorem q11EdgeS003G039082F00LogP0_exact : (q11EdgeS003G039082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082F00LogP0 := by
  have hBridge1 : q11EdgeS003G039082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082F00LogP1_exact : (q11EdgeS003G039082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082F00LogP1 := by
  have hBridge1 : q11EdgeS003G039082F00LogP1 = N3.frac (49613961671643744769) (1193486134137240223992321) := rfl
  have hBridge2 : q11EdgeS003G039082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hInt4 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7043717887 : Int) * (-7043717887 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1092467909889 * 1092467909889 := rfl
  have hBridge8 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F00LogY ^ 2) = (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) := pow_two q11EdgeS003G039082F00LogY
  have hBridge10 : (q11EdgeS003G039082F00LogY ^ 2) = N3.frac (49613961671643744769) (1193486134137240223992321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (49613961671643744769 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1 * 1193486134137240223992321 := rfl
  have hBridge15 : (q11EdgeS003G039082F00LogP0 * (q11EdgeS003G039082F00LogY ^ 2)) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49613961671643744769 : Int) * 1193486134137240223992321 = (49613961671643744769 : Int) * 1193486134137240223992321 := rfl
  have hBridge19 : (q11EdgeS003G039082F00LogP0 * (q11EdgeS003G039082F00LogY ^ 2)) = q11EdgeS003G039082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F00LogY ^ 2) 0 q11EdgeS003G039082F00LogP0 q11EdgeS003G039082F00LogP1 q11EdgeS003G039082F00LogP0_exact hBridge19
theorem q11EdgeS003G039082F00LogP2_exact : (q11EdgeS003G039082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082F00LogP2 := by
  have hBridge1 : q11EdgeS003G039082F00LogP2 = N3.frac (2461545192755334568831559905325614863361) (1424409152377854564742613351035490440639866967041) := rfl
  have hBridge2 : q11EdgeS003G039082F00LogP1 = N3.frac (49613961671643744769) (1193486134137240223992321) := rfl
  have hBridge3 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hInt4 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7043717887 : Int) * (-7043717887 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1092467909889 * 1092467909889 := rfl
  have hBridge8 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F00LogY ^ 2) = (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) := pow_two q11EdgeS003G039082F00LogY
  have hBridge10 : (q11EdgeS003G039082F00LogY ^ 2) = N3.frac (49613961671643744769) (1193486134137240223992321) := hBridge9.trans hBridge8
  have hInt11 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1424409152377854564742613351035490440639866967041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49613961671643744769 : Int) * (49613961671643744769 : Int) * (1424409152377854564742613351035490440639866967041 : Int) = (2461545192755334568831559905325614863361 : Int) * 1193486134137240223992321 * 1193486134137240223992321 := rfl
  have hBridge15 : (q11EdgeS003G039082F00LogP1 * (q11EdgeS003G039082F00LogY ^ 2)) = N3.frac (2461545192755334568831559905325614863361) (1424409152377854564742613351035490440639866967041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1424409152377854564742613351035490440639866967041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1424409152377854564742613351035490440639866967041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2461545192755334568831559905325614863361 : Int) * 1424409152377854564742613351035490440639866967041 = (2461545192755334568831559905325614863361 : Int) * 1424409152377854564742613351035490440639866967041 := rfl
  have hBridge19 : (q11EdgeS003G039082F00LogP1 * (q11EdgeS003G039082F00LogY ^ 2)) = q11EdgeS003G039082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F00LogY ^ 2) 1 q11EdgeS003G039082F00LogP1 q11EdgeS003G039082F00LogP2 q11EdgeS003G039082F00LogP1_exact hBridge19
theorem q11EdgeS003G039082F00LogP3_exact : (q11EdgeS003G039082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082F00LogP3 := by
  have hBridge1 : q11EdgeS003G039082F00LogP3 = N3.frac (122127008846382083020283667723495631736464056046228293508609) (1700012572701148782817963168607721596232074124868741024287233918744092161) := rfl
  have hBridge2 : q11EdgeS003G039082F00LogP2 = N3.frac (2461545192755334568831559905325614863361) (1424409152377854564742613351035490440639866967041) := rfl
  have hBridge3 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hInt4 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7043717887 : Int) * (-7043717887 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1092467909889 * 1092467909889 := rfl
  have hBridge8 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F00LogY ^ 2) = (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) := pow_two q11EdgeS003G039082F00LogY
  have hBridge10 : (q11EdgeS003G039082F00LogY ^ 2) = N3.frac (49613961671643744769) (1193486134137240223992321) := hBridge9.trans hBridge8
  have hInt11 : (1424409152377854564742613351035490440639866967041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1700012572701148782817963168607721596232074124868741024287233918744092161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2461545192755334568831559905325614863361 : Int) * (49613961671643744769 : Int) * (1700012572701148782817963168607721596232074124868741024287233918744092161 : Int) = (122127008846382083020283667723495631736464056046228293508609 : Int) * 1424409152377854564742613351035490440639866967041 * 1193486134137240223992321 := rfl
  have hBridge15 : (q11EdgeS003G039082F00LogP2 * (q11EdgeS003G039082F00LogY ^ 2)) = N3.frac (122127008846382083020283667723495631736464056046228293508609) (1700012572701148782817963168607721596232074124868741024287233918744092161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1700012572701148782817963168607721596232074124868741024287233918744092161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1700012572701148782817963168607721596232074124868741024287233918744092161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122127008846382083020283667723495631736464056046228293508609 : Int) * 1700012572701148782817963168607721596232074124868741024287233918744092161 = (122127008846382083020283667723495631736464056046228293508609 : Int) * 1700012572701148782817963168607721596232074124868741024287233918744092161 := rfl
  have hBridge19 : (q11EdgeS003G039082F00LogP2 * (q11EdgeS003G039082F00LogY ^ 2)) = q11EdgeS003G039082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F00LogY ^ 2) 2 q11EdgeS003G039082F00LogP2 q11EdgeS003G039082F00LogP3 q11EdgeS003G039082F00LogP2_exact hBridge19
theorem q11EdgeS003G039082F00LogP4_exact : (q11EdgeS003G039082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082F00LogP4 := by
  have hBridge1 : q11EdgeS003G039082F00LogP4 = N3.frac (6059204735976897217087968996500443431101993301071465480888147320651602700216321) (2028941433377798104431484035321512305415541454915815697267894806801859049594930911590248180295681) := rfl
  have hBridge2 : q11EdgeS003G039082F00LogP3 = N3.frac (122127008846382083020283667723495631736464056046228293508609) (1700012572701148782817963168607721596232074124868741024287233918744092161) := rfl
  have hBridge3 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hInt4 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7043717887 : Int) * (-7043717887 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1092467909889 * 1092467909889 := rfl
  have hBridge8 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F00LogY ^ 2) = (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) := pow_two q11EdgeS003G039082F00LogY
  have hBridge10 : (q11EdgeS003G039082F00LogY ^ 2) = N3.frac (49613961671643744769) (1193486134137240223992321) := hBridge9.trans hBridge8
  have hInt11 : (1700012572701148782817963168607721596232074124868741024287233918744092161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2028941433377798104431484035321512305415541454915815697267894806801859049594930911590248180295681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122127008846382083020283667723495631736464056046228293508609 : Int) * (49613961671643744769 : Int) * (2028941433377798104431484035321512305415541454915815697267894806801859049594930911590248180295681 : Int) = (6059204735976897217087968996500443431101993301071465480888147320651602700216321 : Int) * 1700012572701148782817963168607721596232074124868741024287233918744092161 * 1193486134137240223992321 := rfl
  have hBridge15 : (q11EdgeS003G039082F00LogP3 * (q11EdgeS003G039082F00LogY ^ 2)) = N3.frac (6059204735976897217087968996500443431101993301071465480888147320651602700216321) (2028941433377798104431484035321512305415541454915815697267894806801859049594930911590248180295681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2028941433377798104431484035321512305415541454915815697267894806801859049594930911590248180295681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2028941433377798104431484035321512305415541454915815697267894806801859049594930911590248180295681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6059204735976897217087968996500443431101993301071465480888147320651602700216321 : Int) * 2028941433377798104431484035321512305415541454915815697267894806801859049594930911590248180295681 = (6059204735976897217087968996500443431101993301071465480888147320651602700216321 : Int) * 2028941433377798104431484035321512305415541454915815697267894806801859049594930911590248180295681 := rfl
  have hBridge19 : (q11EdgeS003G039082F00LogP3 * (q11EdgeS003G039082F00LogY ^ 2)) = q11EdgeS003G039082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F00LogY ^ 2) 3 q11EdgeS003G039082F00LogP3 q11EdgeS003G039082F00LogP4 q11EdgeS003G039082F00LogP3_exact hBridge19
theorem q11EdgeS003G039082F00LogP5_exact : (q11EdgeS003G039082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082F00LogP5 := by
  have hBridge1 : q11EdgeS003G039082F00LogP5 = N3.frac (300621151531400034623194213715960370979529364696010771693621922203495777425023488412362922812174849) (2421513467712939197874529996410635318439840729450963601349420639892091183668572055032345044730957675596524130896053465601) := rfl
  have hBridge2 : q11EdgeS003G039082F00LogP4 = N3.frac (6059204735976897217087968996500443431101993301071465480888147320651602700216321) (2028941433377798104431484035321512305415541454915815697267894806801859049594930911590248180295681) := rfl
  have hBridge3 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hInt4 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7043717887 : Int) * (-7043717887 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1092467909889 * 1092467909889 := rfl
  have hBridge8 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F00LogY ^ 2) = (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) := pow_two q11EdgeS003G039082F00LogY
  have hBridge10 : (q11EdgeS003G039082F00LogY ^ 2) = N3.frac (49613961671643744769) (1193486134137240223992321) := hBridge9.trans hBridge8
  have hInt11 : (2028941433377798104431484035321512305415541454915815697267894806801859049594930911590248180295681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2421513467712939197874529996410635318439840729450963601349420639892091183668572055032345044730957675596524130896053465601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6059204735976897217087968996500443431101993301071465480888147320651602700216321 : Int) * (49613961671643744769 : Int) * (2421513467712939197874529996410635318439840729450963601349420639892091183668572055032345044730957675596524130896053465601 : Int) = (300621151531400034623194213715960370979529364696010771693621922203495777425023488412362922812174849 : Int) * 2028941433377798104431484035321512305415541454915815697267894806801859049594930911590248180295681 * 1193486134137240223992321 := rfl
  have hBridge15 : (q11EdgeS003G039082F00LogP4 * (q11EdgeS003G039082F00LogY ^ 2)) = N3.frac (300621151531400034623194213715960370979529364696010771693621922203495777425023488412362922812174849) (2421513467712939197874529996410635318439840729450963601349420639892091183668572055032345044730957675596524130896053465601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2421513467712939197874529996410635318439840729450963601349420639892091183668572055032345044730957675596524130896053465601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2421513467712939197874529996410635318439840729450963601349420639892091183668572055032345044730957675596524130896053465601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300621151531400034623194213715960370979529364696010771693621922203495777425023488412362922812174849 : Int) * 2421513467712939197874529996410635318439840729450963601349420639892091183668572055032345044730957675596524130896053465601 = (300621151531400034623194213715960370979529364696010771693621922203495777425023488412362922812174849 : Int) * 2421513467712939197874529996410635318439840729450963601349420639892091183668572055032345044730957675596524130896053465601 := rfl
  have hBridge19 : (q11EdgeS003G039082F00LogP4 * (q11EdgeS003G039082F00LogY ^ 2)) = q11EdgeS003G039082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F00LogY ^ 2) 4 q11EdgeS003G039082F00LogP4 q11EdgeS003G039082F00LogP5 q11EdgeS003G039082F00LogP4_exact hBridge19
theorem q11EdgeS003G039082F00LogP6_exact : (q11EdgeS003G039082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082F00LogP6 := by
  have hBridge1 : q11EdgeS003G039082F00LogP6 = N3.frac (14915006289764287564512325758427740487884028166276230428015440012815005746457687790596633855312365236926101007557114881) (2890042747341978675757679563779276183190260695010728294773111327348205325366339728042357334783396142738895002355738087872113466067906740061649921) := rfl
  have hBridge2 : q11EdgeS003G039082F00LogP5 = N3.frac (300621151531400034623194213715960370979529364696010771693621922203495777425023488412362922812174849) (2421513467712939197874529996410635318439840729450963601349420639892091183668572055032345044730957675596524130896053465601) := rfl
  have hBridge3 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hInt4 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7043717887 : Int) * (-7043717887 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1092467909889 * 1092467909889 := rfl
  have hBridge8 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F00LogY ^ 2) = (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) := pow_two q11EdgeS003G039082F00LogY
  have hBridge10 : (q11EdgeS003G039082F00LogY ^ 2) = N3.frac (49613961671643744769) (1193486134137240223992321) := hBridge9.trans hBridge8
  have hInt11 : (2421513467712939197874529996410635318439840729450963601349420639892091183668572055032345044730957675596524130896053465601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2890042747341978675757679563779276183190260695010728294773111327348205325366339728042357334783396142738895002355738087872113466067906740061649921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (300621151531400034623194213715960370979529364696010771693621922203495777425023488412362922812174849 : Int) * (49613961671643744769 : Int) * (2890042747341978675757679563779276183190260695010728294773111327348205325366339728042357334783396142738895002355738087872113466067906740061649921 : Int) = (14915006289764287564512325758427740487884028166276230428015440012815005746457687790596633855312365236926101007557114881 : Int) * 2421513467712939197874529996410635318439840729450963601349420639892091183668572055032345044730957675596524130896053465601 * 1193486134137240223992321 := rfl
  have hBridge15 : (q11EdgeS003G039082F00LogP5 * (q11EdgeS003G039082F00LogY ^ 2)) = N3.frac (14915006289764287564512325758427740487884028166276230428015440012815005746457687790596633855312365236926101007557114881) (2890042747341978675757679563779276183190260695010728294773111327348205325366339728042357334783396142738895002355738087872113466067906740061649921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2890042747341978675757679563779276183190260695010728294773111327348205325366339728042357334783396142738895002355738087872113466067906740061649921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2890042747341978675757679563779276183190260695010728294773111327348205325366339728042357334783396142738895002355738087872113466067906740061649921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14915006289764287564512325758427740487884028166276230428015440012815005746457687790596633855312365236926101007557114881 : Int) * 2890042747341978675757679563779276183190260695010728294773111327348205325366339728042357334783396142738895002355738087872113466067906740061649921 = (14915006289764287564512325758427740487884028166276230428015440012815005746457687790596633855312365236926101007557114881 : Int) * 2890042747341978675757679563779276183190260695010728294773111327348205325366339728042357334783396142738895002355738087872113466067906740061649921 := rfl
  have hBridge19 : (q11EdgeS003G039082F00LogP5 * (q11EdgeS003G039082F00LogY ^ 2)) = q11EdgeS003G039082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F00LogY ^ 2) 5 q11EdgeS003G039082F00LogP5 q11EdgeS003G039082F00LogP6 q11EdgeS003G039082F00LogP5_exact hBridge19
def q11EdgeS003G039082F00LogPositive : QI := ⟨((2272191692969 : Rat) / 1099511627776), ((2272191692971 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082F00LogPositive_exact : logPos q11EdgeS003G039082F00LogArgument q11EdgeS003G039082F00LogK = q11EdgeS003G039082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082F00LogArgument q11EdgeS003G039082F00LogK q11EdgeS003G039082F00LogDown q11EdgeS003G039082F00LogUp q11EdgeS003G039082F00LogY q11EdgeS003G039082F00LogH0 q11EdgeS003G039082F00LogP6 q11EdgeS003G039082F00LogPositive
    q11EdgeS003G039082F00LogDown_exact q11EdgeS003G039082F00LogUp_exact q11EdgeS003G039082F00LogY_exact q11EdgeS003G039082F00LogH0_exact q11EdgeS003G039082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F00LogDown = N3.frac (542712096001) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G039082F00LogUp = N3.frac (1085424192003) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082F00LogY = N3.frac (-7043717887) (1092467909889) := rfl
  have hBridge7 : q11EdgeS003G039082F00LogH0 = N3.frac (932295603915598542028056766778117771251516141342463354705349711604938758949722017013626309177724130791693792932285078104332) (932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385) := rfl
  have hBridge8 : q11EdgeS003G039082F00LogP6 = N3.frac (14915006289764287564512325758427740487884028166276230428015440012815005746457687790596633855312365236926101007557114881) (2890042747341978675757679563779276183190260695010728294773111327348205325366339728042357334783396142738895002355738087872113466067906740061649921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (542712096001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542712096000 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1092467909889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1092467909888 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7043717887 : Int) * 1 < (0 : Int) * 1092467909889 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7043717886 rfl
  have hBridge16 : q11EdgeS003G039082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G039082F00LogY) = N3.frac (7043717887) (1092467909889) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7043717887) (1092467909889))
  have hInt18 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1018488916383561380659027270932080153825032045704398722852038847773236069120666435839476097993385784514018721143045054639308980252891265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7043717887 : Int) * (932295603915598542028056766778117771251516141342463354705349711604938758949722017013626309177724130791693792932285078104332 : Int) * (1018488916383561380659027270932080153825032045704398722852038847773236069120666435839476097993385784514018721143045054639308980252891265 : Int) = (-6566827221271768688794144704006415505556878620643129324180097378221998613953738304916597956688927722008981040304010584426675360586484 : Int) * 1092467909889 * 932282685069481591181694048618094597599338680838620986519526946358455105712400241187452842221418705104661790394980584256385 := rfl
  have hBridge22 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogH0) = N3.frac (-6566827221271768688794144704006415505556878620643129324180097378221998613953738304916597956688927722008981040304010584426675360586484) (1018488916383561380659027270932080153825032045704398722852038847773236069120666435839476097993385784514018721143045054639308980252891265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1018488916383561380659027270932080153825032045704398722852038847773236069120666435839476097993385784514018721143045054639308980252891265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1018488916383561380659027270932080153825032045704398722852038847773236069120666435839476097993385784514018721143045054639308980252891265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6566827221271768688794144704006415505556878620643129324180097378221998613953738304916597956688927722008981040304010584426675360586484 : Int) * (1018488916383561380659027270932080153825032045704398722852038847773236069120666435839476097993385784514018721143045054639308980252891265 : Int) = (-13133654442543537377588289408012831011113757241286258648360194756443997227907476609833195913377855444017962080608021168853350721172968 : Int) * 1 * 1018488916383561380659027270932080153825032045704398722852038847773236069120666435839476097993385784514018721143045054639308980252891265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogH0)) = N3.frac (-13133654442543537377588289408012831011113757241286258648360194756443997227907476609833195913377855444017962080608021168853350721172968) (1018488916383561380659027270932080153825032045704398722852038847773236069120666435839476097993385784514018721143045054639308980252891265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2890042747341978675757679563779276183190260695010728294773111327348205325366339728042357334783396142738895002355738087872113466067906740061649921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3157278959678554754214600226482555121583141577499398830622454015265604356718184355928738799191285422599065327089000920103557217804257399656526312199691968769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7043717887 : Int) * (14915006289764287564512325758427740487884028166276230428015440012815005746457687790596633855312365236926101007557114881 : Int) * (3157278959678554754214600226482555121583141577499398830622454015265604356718184355928738799191285422599065327089000920103557217804257399656526312199691968769 : Int) = (105057096587930217331967135376608316671502835976411694448746020730440565198331802379287020288653476991613370564098772261413576447 : Int) * 1092467909889 * 2890042747341978675757679563779276183190260695010728294773111327348205325366339728042357334783396142738895002355738087872113466067906740061649921 := rfl
  have hBridge32 : ((-q11EdgeS003G039082F00LogY) * q11EdgeS003G039082F00LogP6) = N3.frac (105057096587930217331967135376608316671502835976411694448746020730440565198331802379287020288653476991613370564098772261413576447) (3157278959678554754214600226482555121583141577499398830622454015265604356718184355928738799191285422599065327089000920103557217804257399656526312199691968769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1092467909889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7043717887 : Int) * (-7043717887 : Int) * (1193486134137240223992321 : Int) = (49613961671643744769 : Int) * 1092467909889 * 1092467909889 := rfl
  have hBridge37 : (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) = N3.frac (49613961671643744769) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G039082F00LogY ^ 2) = (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogY) := pow_two q11EdgeS003G039082F00LogY
  have hBridge39 : (q11EdgeS003G039082F00LogY ^ 2) = N3.frac (49613961671643744769) (1193486134137240223992321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1193486134137240223992321 - (49613961671643744769 : Int) * 1) * (1193486134137240223992321 : Int) = (1193436520175568580247552 : Int) * 1 * 1193486134137240223992321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G039082F00LogY ^ 2)) = N3.frac (1193436520175568580247552) (1193486134137240223992321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3157278959678554754214600226482555121583141577499398830622454015265604356718184355928738799191285422599065327089000920103557217804257399656526312199691968769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1193486134137240223992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3157147709626449694512816592155862764118792315690803406367512815310290718747269482528116943348993396575205123027472745206393569281060390780042018103941398528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1193436520175568580247552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (105057096587930217331967135376608316671502835976411694448746020730440565198331802379287020288653476991613370564098772261413576447 : Int) * 1193486134137240223992321 * (3157147709626449694512816592155862764118792315690803406367512815310290718747269482528116943348993396575205123027472745206393569281060390780042018103941398528 : Int) = (105057096587930217331967135376608316671502835976411694448746020730440565198331802379287020288653476991613370564098772261413576447 : Int) * 3157278959678554754214600226482555121583141577499398830622454015265604356718184355928738799191285422599065327089000920103557217804257399656526312199691968769 * (1193436520175568580247552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G039082F00LogY) * q11EdgeS003G039082F00LogP6) / ((1 : Rat) - (q11EdgeS003G039082F00LogY ^ 2))) = N3.frac (105057096587930217331967135376608316671502835976411694448746020730440565198331802379287020288653476991613370564098772261413576447) (3157147709626449694512816592155862764118792315690803406367512815310290718747269482528116943348993396575205123027472745206393569281060390780042018103941398528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3157147709626449694512816592155862764118792315690803406367512815310290718747269482528116943348993396575205123027472745206393569281060390780042018103941398528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1578573854813224847256408296077931382059396157845401703183756407655145359373634741264058471674496698287602561513736372603196784640530195390021009051970699264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (105057096587930217331967135376608316671502835976411694448746020730440565198331802379287020288653476991613370564098772261413576447 : Int) * (1578573854813224847256408296077931382059396157845401703183756407655145359373634741264058471674496698287602561513736372603196784640530195390021009051970699264 : Int) = (105057096587930217331967135376608316671502835976411694448746020730440565198331802379287020288653476991613370564098772261413576447 : Int) * 1 * 3157147709626449694512816592155862764118792315690803406367512815310290718747269482528116943348993396575205123027472745206393569281060390780042018103941398528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G039082F00LogY) * q11EdgeS003G039082F00LogP6) / ((1 : Rat) - (q11EdgeS003G039082F00LogY ^ 2)))) = N3.frac (105057096587930217331967135376608316671502835976411694448746020730440565198331802379287020288653476991613370564098772261413576447) (1578573854813224847256408296077931382059396157845401703183756407655145359373634741264058471674496698287602561513736372603196784640530195390021009051970699264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G039082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G039082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G039082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G039082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1085424192003 : Int) * 549755813888 - (542712096001 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G039082F00LogUp - q11EdgeS003G039082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085424192002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (542712096001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1085424192002 : Int) = (1 : Int) * 1099511627776 * (542712096001 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G039082F00LogUp - q11EdgeS003G039082F00LogDown) / q11EdgeS003G039082F00LogDown) = N3.frac (1) (1085424192002) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1018488916383561380659027270932080153825032045704398722852038847773236069120666435839476097993385784514018721143045054639308980252891265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1578573854813224847256408296077931382059396157845401703183756407655145359373634741264058471674496698287602561513736372603196784640530195390021009051970699264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (607750934103091566193717193990003582092867520770479655725746216947230963358849375386662511594681228840726986182788503452230762086604125225158088485008719216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13133654442543537377588289408012831011113757241286258648360194756443997227907476609833195913377855444017962080608021168853350721172968 : Int) * 1578573854813224847256408296077931382059396157845401703183756407655145359373634741264058471674496698287602561513736372603196784640530195390021009051970699264 - (105057096587930217331967135376608316671502835976411694448746020730440565198331802379287020288653476991613370564098772261413576447 : Int) * 1018488916383561380659027270932080153825032045704398722852038847773236069120666435839476097993385784514018721143045054639308980252891265) * (607750934103091566193717193990003582092867520770479655725746216947230963358849375386662511594681228840726986182788503452230762086604125225158088485008719216640 : Int) = (-7837091427548778130169108527433147545424270346856883002443938505355084975615865933965019757656852170989159856761909928984791460381326226548856622580852219263 : Int) * 1018488916383561380659027270932080153825032045704398722852038847773236069120666435839476097993385784514018721143045054639308980252891265 * 1578573854813224847256408296077931382059396157845401703183756407655145359373634741264058471674496698287602561513736372603196784640530195390021009051970699264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F00LogY) * q11EdgeS003G039082F00LogP6) / ((1 : Rat) - (q11EdgeS003G039082F00LogY ^ 2))))) = N3.frac (-7837091427548778130169108527433147545424270346856883002443938505355084975615865933965019757656852170989159856761909928984791460381326226548856622580852219263) (607750934103091566193717193990003582092867520770479655725746216947230963358849375386662511594681228840726986182788503452230762086604125225158088485008719216640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G039082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (607750934103091566193717193990003582092867520770479655725746216947230963358849375386662511594681228840726986182788503452230762086604125225158088485008719216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (57959645662602573985454291724205358704840423657463040897917386717532249771008431948343516501873133548805903070715761513922764023456966898456391190052864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7837091427548778130169108527433147545424270346856883002443938505355084975615865933965019757656852170989159856761909928984791460381326226548856622580852219263 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 607750934103091566193717193990003582092867520770479655725746216947230963358849375386662511594681228840726986182788503452230762086604125225158088485008719216640) * (57959645662602573985454291724205358704840423657463040897917386717532249771008431948343516501873133548805903070715761513922764023456966898456391190052864000000000000000000000 : Int) = (119776291650881225735777403344487283635870103435504771411745005388940694010944061724292400181865759882753274091228724160389655851807551342812967680941698811573971878882701489 : Int) * 607750934103091566193717193990003582092867520770479655725746216947230963358849375386662511594681228840726986182788503452230762086604125225158088485008719216640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F00LogY) * q11EdgeS003G039082F00LogP6) / ((1 : Rat) - (q11EdgeS003G039082F00LogY ^ 2))))) + ((q11EdgeS003G039082F00LogK : Rat) * L2.lo)) = N3.frac (119776291650881225735777403344487283635870103435504771411745005388940694010944061724292400181865759882753274091228724160389655851807551342812967680941698811573971878882701489) (57959645662602573985454291724205358704840423657463040897917386717532249771008431948343516501873133548805903070715761513922764023456966898456391190052864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1018488916383561380659027270932080153825032045704398722852038847773236069120666435839476097993385784514018721143045054639308980252891265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1578573854813224847256408296077931382059396157845401703183756407655145359373634741264058471674496698287602561513736372603196784640530195390021009051970699264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (202583644701030522064572397996667860697622506923493218575248738982410321119616458462220837198227076280242328727596167817410254028868041741719362828336239738880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13133654442543537377588289408012831011113757241286258648360194756443997227907476609833195913377855444017962080608021168853350721172968 : Int) * 1578573854813224847256408296077931382059396157845401703183756407655145359373634741264058471674496698287602561513736372603196784640530195390021009051970699264 + (105057096587930217331967135376608316671502835976411694448746020730440565198331802379287020288653476991613370564098772261413576447 : Int) * 1018488916383561380659027270932080153825032045704398722852038847773236069120666435839476097993385784514018721143045054639308980252891265) * (202583644701030522064572397996667860697622506923493218575248738982410321119616458462220837198227076280242328727596167817410254028868041741719362828336239738880 : Int) = (-2612363809182926043389702815513061057572667667080729587485178222765967091259620402810194598405872322757890674903634768907204725613010297397600660430799451691 : Int) * 1018488916383561380659027270932080153825032045704398722852038847773236069120666435839476097993385784514018721143045054639308980252891265 * 1578573854813224847256408296077931382059396157845401703183756407655145359373634741264058471674496698287602561513736372603196784640530195390021009051970699264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F00LogY) * q11EdgeS003G039082F00LogP6) / ((1 : Rat) - (q11EdgeS003G039082F00LogY ^ 2))))) = N3.frac (-2612363809182926043389702815513061057572667667080729587485178222765967091259620402810194598405872322757890674903634768907204725613010297397600660430799451691) (202583644701030522064572397996667860697622506923493218575248738982410321119616458462220837198227076280242328727596167817410254028868041741719362828336239738880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (202583644701030522064572397996667860697622506923493218575248738982410321119616458462220837198227076280242328727596167817410254028868041741719362828336239738880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085424192002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (202583644701030522064572397996667860697622506923493218575248738982410321119616458462220837198227076280242328727596167817410254028868041741719362828336239738880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2612363809182926043389702815513061057572667667080729587485178222765967091259620402810194598405872322757890674903634768907204725613010297397600660430799451691 : Int) * 1085424192002 + (1 : Int) * 202583644701030522064572397996667860697622506923493218575248738982410321119616458462220837198227076280242328727596167817410254028868041741719362828336239738880) * (202583644701030522064572397996667860697622506923493218575248738982410321119616458462220837198227076280242328727596167817410254028868041741719362828336239738880 : Int) = (-2612363808996285975668918827376991551190783263969085344607210444718236970807030692262531331433907217833931926368210186044650176385048051158655474612385822251 : Int) * 202583644701030522064572397996667860697622506923493218575248738982410321119616458462220837198227076280242328727596167817410254028868041741719362828336239738880 * 1085424192002 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F00LogY) * q11EdgeS003G039082F00LogP6) / ((1 : Rat) - (q11EdgeS003G039082F00LogY ^ 2))))) + ((q11EdgeS003G039082F00LogUp - q11EdgeS003G039082F00LogDown) / q11EdgeS003G039082F00LogDown)) = N3.frac (-2612363808996285975668918827376991551190783263969085344607210444718236970807030692262531331433907217833931926368210186044650176385048051158655474612385822251) (202583644701030522064572397996667860697622506923493218575248738982410321119616458462220837198227076280242328727596167817410254028868041741719362828336239738880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G039082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (202583644701030522064572397996667860697622506923493218575248738982410321119616458462220837198227076280242328727596167817410254028868041741719362828336239738880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19319881887534191328484763908068452901613474552487680299305795572510749923669477316114505500624377849601967690238587171307588007818988966152130396684288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2612363808996285975668918827376991551190783263969085344607210444718236970807030692262531331433907217833931926368210186044650176385048051158655474612385822251 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 202583644701030522064572397996667860697622506923493218575248738982410321119616458462220837198227076280242328727596167817410254028868041741719362828336239738880) * (19319881887534191328484763908068452901613474552487680299305795572510749923669477316114505500624377849601967690238587171307588007818988966152130396684288000000000000000000000 : Int) = (39925430550311541295883524250701345661420643105087221450593319493632335175277990251354706979892488765456718538515848468444203047257235754389574892524551863944860001696526277 : Int) * 202583644701030522064572397996667860697622506923493218575248738982410321119616458462220837198227076280242328727596167817410254028868041741719362828336239738880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F00LogY) * q11EdgeS003G039082F00LogP6) / ((1 : Rat) - (q11EdgeS003G039082F00LogY ^ 2))))) + ((q11EdgeS003G039082F00LogUp - q11EdgeS003G039082F00LogDown) / q11EdgeS003G039082F00LogDown)) + ((q11EdgeS003G039082F00LogK : Rat) * L2.hi)) = N3.frac (39925430550311541295883524250701345661420643105087221450593319493632335175277990251354706979892488765456718538515848468444203047257235754389574892524551863944860001696526277) (19319881887534191328484763908068452901613474552487680299305795572510749923669477316114505500624377849601967690238587171307588007818988966152130396684288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (57959645662602573985454291724205358704840423657463040897917386717532249771008431948343516501873133548805903070715761513922764023456966898456391190052864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2272191692969 : Int) * 57959645662602573985454291724205358704840423657463040897917386717532249771008431948343516501873133548805903070715761513922764023456966898456391190052864000000000000000000000 ≤ (119776291650881225735777403344487283635870103435504771411745005388940694010944061724292400181865759882753274091228724160389655851807551342812967680941698811573971878882701489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41034458956251338706739674834861685227195197756747567822198059257228101877072330183316107486895418009819744605509757286792963903560082649133388101309313183968234338688958464 rfl
  have hInt115 : (119776291650881225735777403344487283635870103435504771411745005388940694010944061724292400181865759882753274091228724160389655851807551342812967680941698811573971878882701489 : Int) * 1099511627776 < ((2272191692969 : Int)+1) * 57959645662602573985454291724205358704840423657463040897917386717532249771008431948343516501873133548805903070715761513922764023456966898456391190052864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16925186706351235278714616889343673477645225900715473075719327460304147893936101765027409014977715538986158465206004227129800119896884249323003088743550816031765661311041535 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F00LogY) * q11EdgeS003G039082F00LogP6) / ((1 : Rat) - (q11EdgeS003G039082F00LogY ^ 2))))) + ((q11EdgeS003G039082F00LogK : Rat) * L2.lo))) = N3.frac (2272191692969) 1099511627776 := root129_rdn_cert (2272191692969 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19319881887534191328484763908068452901613474552487680299305795572510749923669477316114505500624377849601967690238587171307588007818988966152130396684288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2272191692971 : Int)-1) * 19319881887534191328484763908068452901613474552487680299305795572510749923669477316114505500624377849601967690238587171307588007818988966152130396684288000000000000000000000 < (39925430550311541295883524250701345661420643105087221450593319493632335175277990251354706979892488765456718538515848468444203047257235754389574892524551863944860001696526277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13928900726649107863395836656417077142206459251092719798989652851077396955643144783016725843046273632580372718530458627364600188109634710060248651892545173781728389027069951 rfl
  have hInt119 : (39925430550311541295883524250701345661420643105087221450593319493632335175277990251354706979892488765456718538515848468444203047257235754389574892524551863944860001696526277 : Int) * 1099511627776 ≤ (2272191692971 : Int) * 19319881887534191328484763908068452901613474552487680299305795572510749923669477316114505500624377849601967690238587171307588007818988966152130396684288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5390981160885083465088927251651375759407015301394960500316142721433352968026332533097779657578104217021594971708128543942987819709354256091881744791742826218271610972930048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F00LogY) * q11EdgeS003G039082F00LogP6) / ((1 : Rat) - (q11EdgeS003G039082F00LogY ^ 2))))) + ((q11EdgeS003G039082F00LogUp - q11EdgeS003G039082F00LogDown) / q11EdgeS003G039082F00LogDown)) + ((q11EdgeS003G039082F00LogK : Rat) * L2.hi))) = N3.frac (2272191692971) 1099511627776 := root129_rup_cert (2272191692971 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G039082F00LogPositive.lo = N3.frac (2272191692969) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G039082F00LogPositive.hi = N3.frac (2272191692971) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2272191692969 : Int) * 1099511627776 = (2272191692969 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F00LogY) * q11EdgeS003G039082F00LogP6) / ((1 : Rat) - (q11EdgeS003G039082F00LogY ^ 2))))) + ((q11EdgeS003G039082F00LogK : Rat) * L2.lo))) = q11EdgeS003G039082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2272191692971 : Int) * 1099511627776 = (2272191692971 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G039082F00LogY * q11EdgeS003G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F00LogY) * q11EdgeS003G039082F00LogP6) / ((1 : Rat) - (q11EdgeS003G039082F00LogY ^ 2))))) + ((q11EdgeS003G039082F00LogUp - q11EdgeS003G039082F00LogDown) / q11EdgeS003G039082F00LogDown)) + ((q11EdgeS003G039082F00LogK : Rat) * L2.hi))) = q11EdgeS003G039082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G039082F00LogValue : QI := ⟨((2272191692969 : Rat) / 1099511627776), ((2272191692971 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082F00LogValue_exact : logI q11EdgeS003G039082F00LogArgument = q11EdgeS003G039082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082F00LogArgument q11EdgeS003G039082F00LogK q11EdgeS003G039082F00LogPositive q11EdgeS003G039082F00LogValue q11EdgeS003G039082F00LogK_exact q11EdgeS003G039082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F00LogArgument = N3.frac (222310742098649326353453958394664228173047081) (28149506860782284146139968527831702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt7 : (0 : Int) * 28149506860782284146139968527831702025000000 < (222310742098649326353453958394664228173047081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222310742098649326353453958394664228173047080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082F00LogPositive.lo = N3.frac (2272191692969) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G039082F00LogPositive.hi = N3.frac (2272191692971) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G039082F00LogValue.lo = N3.frac (2272191692969) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G039082F00LogValue.hi = N3.frac (2272191692971) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2272191692969 : Int) * 1099511627776 = (2272191692969 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G039082F00LogPositive.lo = q11EdgeS003G039082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2272191692971 : Int) * 1099511627776 = (2272191692971 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G039082F00LogPositive.hi = q11EdgeS003G039082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082F00AtanMagnitude : Rat := ((14638902687498887889741 : Rat) / 2830772015650000000000)
def q11EdgeS003G039082F00AtanReduced : Rat := ((2830772015650000000000 : Rat) / 14638902687498887889741)
def q11EdgeS003G039082F00AtanRatio : Rat := ((-3315814624898887889741 : Rat) / 61386382765645551558964)
def q11EdgeS003G039082F00AtanDown : Rat := ((-29695321433 : Rat) / 549755813888)
def q11EdgeS003G039082F00AtanUp : Rat := ((-59390642865 : Rat) / 1099511627776)
def q11EdgeS003G039082F00AtanIndex : Nat := 1
theorem q11EdgeS003G039082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082F00AtanArgument = q11EdgeS003G039082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082F00AtanArgument = N3.frac (14638902687498887889741) (2830772015650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (0 : Int) * 2830772015650000000000 ≤ (14638902687498887889741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14638902687498887889741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082F00AtanMagnitude = N3.frac (14638902687498887889741) (2830772015650000000000) := rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14638902687498887889741 : Int) * 2830772015650000000000 = (14638902687498887889741 : Int) * 2830772015650000000000 := rfl
  have hBridge11 : q11EdgeS003G039082F00AtanArgument = q11EdgeS003G039082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082F00AtanMagnitude = q11EdgeS003G039082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G039082F00AtanMagnitude = N3.frac (14638902687498887889741) (2830772015650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (1 : Int) * 2830772015650000000000 < (14638902687498887889741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11808130671848887889740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14638902687498887889741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14638902687498887889741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2830772015650000000000 * (14638902687498887889741 : Int) = (2830772015650000000000 : Int) * 1 * (14638902687498887889741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082F00AtanMagnitude) = N3.frac (2830772015650000000000) (14638902687498887889741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082F00AtanReduced = N3.frac (2830772015650000000000) (14638902687498887889741) := rfl
  have hInt14 : (14638902687498887889741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14638902687498887889741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2830772015650000000000 : Int) * 14638902687498887889741 = (2830772015650000000000 : Int) * 14638902687498887889741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082F00AtanMagnitude) = q11EdgeS003G039082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082F00AtanIndex_exact : atIdx q11EdgeS003G039082F00AtanReduced = q11EdgeS003G039082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G039082F00AtanReduced = N3.frac (2830772015650000000000) (14638902687498887889741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14638902687498887889741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14638902687498887889740 rfl
  have hInt12 : (1 : Int) * 14638902687498887889741 ≤ (2830772015650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8007273437701112110259 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14638902687498887889741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14638902687498887889740 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2830772015650000000000 : Int) * 8 < (3 : Int) * 14638902687498887889741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21270531937296663669222 rfl
  have hBridge25 : q11EdgeS003G039082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G039082F00AtanIndex]
theorem q11EdgeS003G039082F00AtanRatio_exact : (q11EdgeS003G039082F00AtanReduced - (q11EdgeS003G039082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082F00AtanReduced * ((q11EdgeS003G039082F00AtanIndex : Rat) / 4)) = q11EdgeS003G039082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G039082F00AtanReduced = N3.frac (2830772015650000000000) (14638902687498887889741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G039082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G039082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G039082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14638902687498887889741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58555610749995551558964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2830772015650000000000 : Int) * 4 - (1 : Int) * 14638902687498887889741) * (58555610749995551558964 : Int) = (-3315814624898887889741 : Int) * 14638902687498887889741 * 4 := rfl
  have hBridge16 : (q11EdgeS003G039082F00AtanReduced - ((q11EdgeS003G039082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3315814624898887889741) (58555610749995551558964) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14638902687498887889741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14638902687498887889741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2830772015650000000000 : Int) * (1 : Int) * (14638902687498887889741 : Int) = (707693003912500000000 : Int) * 14638902687498887889741 * 4 := rfl
  have hBridge22 : (q11EdgeS003G039082F00AtanReduced * ((q11EdgeS003G039082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (707693003912500000000) (14638902687498887889741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14638902687498887889741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14638902687498887889741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14638902687498887889741 + (707693003912500000000 : Int) * 1) * (14638902687498887889741 : Int) = (15346595691411387889741 : Int) * 1 * 14638902687498887889741 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082F00AtanReduced * ((q11EdgeS003G039082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15346595691411387889741) (14638902687498887889741) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (58555610749995551558964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14638902687498887889741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61386382765645551558964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15346595691411387889741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3315814624898887889741 : Int) * 14638902687498887889741 * (61386382765645551558964 : Int) = (-3315814624898887889741 : Int) * 58555610749995551558964 * (15346595691411387889741 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082F00AtanReduced - ((q11EdgeS003G039082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082F00AtanReduced * ((q11EdgeS003G039082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3315814624898887889741) (61386382765645551558964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082F00AtanRatio = N3.frac (-3315814624898887889741) (61386382765645551558964) := rfl
  have hInt35 : (61386382765645551558964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (61386382765645551558964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3315814624898887889741 : Int) * 61386382765645551558964 = (-3315814624898887889741 : Int) * 61386382765645551558964 := rfl
  have hBridge38 : ((q11EdgeS003G039082F00AtanReduced - ((q11EdgeS003G039082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082F00AtanReduced * ((q11EdgeS003G039082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082F00AtanDown_exact : rdn q11EdgeS003G039082F00AtanRatio = q11EdgeS003G039082F00AtanDown := by
  have hBridge1 : q11EdgeS003G039082F00AtanRatio = N3.frac (-3315814624898887889741) (61386382765645551558964) := rfl
  have hInt2 : 0 < (61386382765645551558964 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-59390642866 : Int) * 61386382765645551558964 ≤ (-3315814624898887889741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43989243518759943904808 rfl
  have hInt4 : (-3315814624898887889741 : Int) * 1099511627776 < ((-59390642866 : Int)+1) * 61386382765645551558964 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17397139246885607654155 rfl
  have hBridge5 : (rdn q11EdgeS003G039082F00AtanRatio) = N3.frac (-59390642866) 1099511627776 := root129_rdn_cert (-59390642866 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59390642866 : Int) * 549755813888 = (-29695321433 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082F00AtanRatio) = q11EdgeS003G039082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082F00AtanUp_exact : rup q11EdgeS003G039082F00AtanRatio = q11EdgeS003G039082F00AtanUp := by
  have hBridge1 : q11EdgeS003G039082F00AtanRatio = N3.frac (-3315814624898887889741) (61386382765645551558964) := rfl
  have hInt2 : 0 < (61386382765645551558964 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-59390642865 : Int)-1) * 61386382765645551558964 < (-3315814624898887889741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43989243518759943904807 rfl
  have hInt4 : (-3315814624898887889741 : Int) * 1099511627776 ≤ (-59390642865 : Int) * 61386382765645551558964 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17397139246885607654156 rfl
  have hBridge5 : (rup q11EdgeS003G039082F00AtanRatio) = N3.frac (-59390642865) 1099511627776 := root129_rup_cert (-59390642865 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082F00AtanUp = N3.frac (-59390642865) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59390642865 : Int) * 1099511627776 = (-59390642865 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082F00AtanRatio) = q11EdgeS003G039082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082F00AtanH0 : Rat := ((8729305740469938182142745781567326637944988496478650278178568405761749016165929082933514816520786017673068825767746315317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G039082F00AtanH1 : Rat := ((9620137326433904643477874269237680625993134599561438174261011332424948634086405526014274143985787 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G039082F00AtanH2 : Rat := ((19091859820063204638185130892778373679026036892113320188329520673061294037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G039082F00AtanH3 : Rat := ((9022568994716891778010495634573130030129452361055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G039082F00AtanH4 : Rat := ((3316609694905147527880583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G039082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082F00AtanP1 : Rat := ((881812115009189173489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G039082F00AtanP2 : Rat := ((777592606176979474018958479379410940433121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G039082F00AtanP3 : Rat := ((685690580668429767658169244223494426379574481247179593670729169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G039082F00AtanP4 : Rat := ((604650261181107096853144168996894031249778067482429723353803812486263291675073800641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G039082F00AtanP5 : Rat := ((533187925652970683267743259225141221851284085322596877844325829370723619839864618740863028285968748406449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G039082F00AtanP6 : Rat := ((470171572417408390596388975911093204260895157142276497361755621589048164671778371805727662278037557956699353463174052147430561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G039082F00AtanH6_exact : hsum (-q11EdgeS003G039082F00AtanDown ^ 2) 6 0 = q11EdgeS003G039082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29695321433 : Int) * (-29695321433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881812115009189173489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00AtanDown ^ 2) = (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) := pow_two q11EdgeS003G039082F00AtanDown
  have hBridge8 : (q11EdgeS003G039082F00AtanDown ^ 2) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F00AtanDown ^ 2)) = N3.frac (-881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082F00AtanH5_exact : hsum (-q11EdgeS003G039082F00AtanDown ^ 2) 5 1 = q11EdgeS003G039082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29695321433 : Int) * (-29695321433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881812115009189173489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00AtanDown ^ 2) = (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) := pow_two q11EdgeS003G039082F00AtanDown
  have hBridge8 : (q11EdgeS003G039082F00AtanDown ^ 2) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F00AtanDown ^ 2)) = N3.frac (-881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-881812115009189173489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH6)) = q11EdgeS003G039082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F00AtanDown ^ 2) 5 0 q11EdgeS003G039082F00AtanH6 q11EdgeS003G039082F00AtanH5 q11EdgeS003G039082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b436827d1e65a1eb : q11EdgeS003G039082F00AtanH4 = N3.frac (3316609694905147527880583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F00AtanH4_exact : hsum (-q11EdgeS003G039082F00AtanDown ^ 2) 4 2 = q11EdgeS003G039082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29695321433 : Int) * (-29695321433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881812115009189173489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00AtanDown ^ 2) = (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) := pow_two q11EdgeS003G039082F00AtanDown
  have hBridge8 : (q11EdgeS003G039082F00AtanDown ^ 2) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F00AtanDown ^ 2)) = N3.frac (-881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F00AtanH4 = N3.frac (3316609694905147527880583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b436827d1e65a1eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-881812115009189173489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-881812115009189173489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH5) = N3.frac (-881812115009189173489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-881812115009189173489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316609694905147527880583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH5)) = N3.frac (3316609694905147527880583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316609694905147527880583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316609694905147527880583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH5)) = q11EdgeS003G039082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F00AtanDown ^ 2) 4 1 q11EdgeS003G039082F00AtanH5 q11EdgeS003G039082F00AtanH4 q11EdgeS003G039082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_975dadcb9f53951b : q11EdgeS003G039082F00AtanH3 = N3.frac (9022568994716891778010495634573130030129452361055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F00AtanH3_exact : hsum (-q11EdgeS003G039082F00AtanDown ^ 2) 3 3 = q11EdgeS003G039082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29695321433 : Int) * (-29695321433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881812115009189173489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00AtanDown ^ 2) = (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) := pow_two q11EdgeS003G039082F00AtanDown
  have hBridge8 : (q11EdgeS003G039082F00AtanDown ^ 2) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F00AtanDown ^ 2)) = N3.frac (-881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F00AtanH3 = N3.frac (9022568994716891778010495634573130030129452361055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_975dadcb9f53951b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F00AtanH4 = N3.frac (3316609694905147527880583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b436827d1e65a1eb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-881812115009189173489 : Int) * (3316609694905147527880583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2924626609724289767829181122695879141661464087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH4) = N3.frac (-2924626609724289767829181122695879141661464087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2924626609724289767829181122695879141661464087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9022568994716891778010495634573130030129452361055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH4)) = N3.frac (9022568994716891778010495634573130030129452361055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9022568994716891778010495634573130030129452361055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9022568994716891778010495634573130030129452361055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH4)) = q11EdgeS003G039082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F00AtanDown ^ 2) 3 2 q11EdgeS003G039082F00AtanH4 q11EdgeS003G039082F00AtanH3 q11EdgeS003G039082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_da31854c698b9485 : q11EdgeS003G039082F00AtanH2 = N3.frac (19091859820063204638185130892778373679026036892113320188329520673061294037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F00AtanH2_exact : hsum (-q11EdgeS003G039082F00AtanDown ^ 2) 2 4 = q11EdgeS003G039082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29695321433 : Int) * (-29695321433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881812115009189173489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00AtanDown ^ 2) = (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) := pow_two q11EdgeS003G039082F00AtanDown
  have hBridge8 : (q11EdgeS003G039082F00AtanDown ^ 2) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F00AtanDown ^ 2)) = N3.frac (-881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F00AtanH2 = N3.frac (19091859820063204638185130892778373679026036892113320188329520673061294037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_da31854c698b9485
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F00AtanH3 = N3.frac (9022568994716891778010495634573130030129452361055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_975dadcb9f53951b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-881812115009189173489 : Int) * (9022568994716891778010495634573130030129452361055 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-7956210648047636116802471490708175033687435748598268516199295062070895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH3) = N3.frac (-7956210648047636116802471490708175033687435748598268516199295062070895) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-7956210648047636116802471490708175033687435748598268516199295062070895 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19091859820063204638185130892778373679026036892113320188329520673061294037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH3)) = N3.frac (19091859820063204638185130892778373679026036892113320188329520673061294037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19091859820063204638185130892778373679026036892113320188329520673061294037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19091859820063204638185130892778373679026036892113320188329520673061294037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH3)) = q11EdgeS003G039082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F00AtanDown ^ 2) 2 3 q11EdgeS003G039082F00AtanH3 q11EdgeS003G039082F00AtanH2 q11EdgeS003G039082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6dc21fa6ca06396c : q11EdgeS003G039082F00AtanH1 = N3.frac (9620137326433904643477874269237680625993134599561438174261011332424948634086405526014274143985787) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F00AtanH1_exact : hsum (-q11EdgeS003G039082F00AtanDown ^ 2) 1 5 = q11EdgeS003G039082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29695321433 : Int) * (-29695321433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881812115009189173489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00AtanDown ^ 2) = (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) := pow_two q11EdgeS003G039082F00AtanDown
  have hBridge8 : (q11EdgeS003G039082F00AtanDown ^ 2) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F00AtanDown ^ 2)) = N3.frac (-881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F00AtanH1 = N3.frac (9620137326433904643477874269237680625993134599561438174261011332424948634086405526014274143985787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6dc21fa6ca06396c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F00AtanH2 = N3.frac (19091859820063204638185130892778373679026036892113320188329520673061294037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_da31854c698b9485
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-881812115009189173489 : Int) * (19091859820063204638185130892778373679026036892113320188329520673061294037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-16835433287388892327790069144478328562036194664866315148492796616706769337968830534636834185093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH2) = N3.frac (-16835433287388892327790069144478328562036194664866315148492796616706769337968830534636834185093) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-16835433287388892327790069144478328562036194664866315148492796616706769337968830534636834185093 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9620137326433904643477874269237680625993134599561438174261011332424948634086405526014274143985787 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH2)) = N3.frac (9620137326433904643477874269237680625993134599561438174261011332424948634086405526014274143985787) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9620137326433904643477874269237680625993134599561438174261011332424948634086405526014274143985787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9620137326433904643477874269237680625993134599561438174261011332424948634086405526014274143985787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH2)) = q11EdgeS003G039082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F00AtanDown ^ 2) 1 4 q11EdgeS003G039082F00AtanH2 q11EdgeS003G039082F00AtanH1 q11EdgeS003G039082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_44f8975c246ee171 : q11EdgeS003G039082F00AtanH0 = N3.frac (8729305740469938182142745781567326637944988496478650278178568405761749016165929082933514816520786017673068825767746315317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F00AtanH0_exact : hsum (-q11EdgeS003G039082F00AtanDown ^ 2) 0 6 = q11EdgeS003G039082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29695321433 : Int) * (-29695321433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881812115009189173489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F00AtanDown ^ 2) = (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) := pow_two q11EdgeS003G039082F00AtanDown
  have hBridge8 : (q11EdgeS003G039082F00AtanDown ^ 2) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F00AtanDown ^ 2)) = N3.frac (-881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F00AtanH0 = N3.frac (8729305740469938182142745781567326637944988496478650278178568405761749016165929082933514816520786017673068825767746315317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_44f8975c246ee171
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F00AtanH1 = N3.frac (9620137326433904643477874269237680625993134599561438174261011332424948634086405526014274143985787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6dc21fa6ca06396c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-881812115009189173489 : Int) * (9620137326433904643477874269237680625993134599561438174261011332424948634086405526014274143985787 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-8483153642501527972254151040521159469494484139767174905645139563782243881292342253712868162492874832208997362693200843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH1) = N3.frac (-8483153642501527972254151040521159469494484139767174905645139563782243881292342253712868162492874832208997362693200843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-8483153642501527972254151040521159469494484139767174905645139563782243881292342253712868162492874832208997362693200843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8729305740469938182142745781567326637944988496478650278178568405761749016165929082933514816520786017673068825767746315317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH1)) = N3.frac (8729305740469938182142745781567326637944988496478650278178568405761749016165929082933514816520786017673068825767746315317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8729305740469938182142745781567326637944988496478650278178568405761749016165929082933514816520786017673068825767746315317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8729305740469938182142745781567326637944988496478650278178568405761749016165929082933514816520786017673068825767746315317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082F00AtanDown ^ 2)) * q11EdgeS003G039082F00AtanH1)) = q11EdgeS003G039082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F00AtanDown ^ 2) 0 5 q11EdgeS003G039082F00AtanH1 q11EdgeS003G039082F00AtanH0 q11EdgeS003G039082F00AtanH1_exact hBridge33
theorem q11EdgeS003G039082F00AtanP0_exact : (q11EdgeS003G039082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G039082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2876b351bfb57ca0 : q11EdgeS003G039082F00AtanP1 = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F00AtanP1_exact : (q11EdgeS003G039082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G039082F00AtanP1 = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2876b351bfb57ca0
  have hBridge2 : q11EdgeS003G039082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29695321433 : Int) * (-29695321433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881812115009189173489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F00AtanDown ^ 2) = (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) := pow_two q11EdgeS003G039082F00AtanDown
  have hBridge10 : (q11EdgeS003G039082F00AtanDown ^ 2) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (881812115009189173489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881812115009189173489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F00AtanP0 * (q11EdgeS003G039082F00AtanDown ^ 2)) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (881812115009189173489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (881812115009189173489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F00AtanP0 * (q11EdgeS003G039082F00AtanDown ^ 2)) = q11EdgeS003G039082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F00AtanDown ^ 2) 0 q11EdgeS003G039082F00AtanP0 q11EdgeS003G039082F00AtanP1 q11EdgeS003G039082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9b3b4c5e588eecb5 : q11EdgeS003G039082F00AtanP2 = N3.frac (777592606176979474018958479379410940433121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F00AtanP2_exact : (q11EdgeS003G039082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G039082F00AtanP2 = N3.frac (777592606176979474018958479379410940433121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9b3b4c5e588eecb5
  have hBridge2 : q11EdgeS003G039082F00AtanP1 = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2876b351bfb57ca0
  have hBridge3 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29695321433 : Int) * (-29695321433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881812115009189173489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F00AtanDown ^ 2) = (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) := pow_two q11EdgeS003G039082F00AtanDown
  have hBridge10 : (q11EdgeS003G039082F00AtanDown ^ 2) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (881812115009189173489 : Int) * (881812115009189173489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (777592606176979474018958479379410940433121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F00AtanP1 * (q11EdgeS003G039082F00AtanDown ^ 2)) = N3.frac (777592606176979474018958479379410940433121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (777592606176979474018958479379410940433121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (777592606176979474018958479379410940433121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F00AtanP1 * (q11EdgeS003G039082F00AtanDown ^ 2)) = q11EdgeS003G039082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F00AtanDown ^ 2) 1 q11EdgeS003G039082F00AtanP1 q11EdgeS003G039082F00AtanP2 q11EdgeS003G039082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8844bcfbb76dfed5 : q11EdgeS003G039082F00AtanP3 = N3.frac (685690580668429767658169244223494426379574481247179593670729169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F00AtanP3_exact : (q11EdgeS003G039082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G039082F00AtanP3 = N3.frac (685690580668429767658169244223494426379574481247179593670729169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8844bcfbb76dfed5
  have hBridge2 : q11EdgeS003G039082F00AtanP2 = N3.frac (777592606176979474018958479379410940433121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9b3b4c5e588eecb5
  have hBridge3 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29695321433 : Int) * (-29695321433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881812115009189173489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F00AtanDown ^ 2) = (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) := pow_two q11EdgeS003G039082F00AtanDown
  have hBridge10 : (q11EdgeS003G039082F00AtanDown ^ 2) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (777592606176979474018958479379410940433121 : Int) * (881812115009189173489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (685690580668429767658169244223494426379574481247179593670729169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F00AtanP2 * (q11EdgeS003G039082F00AtanDown ^ 2)) = N3.frac (685690580668429767658169244223494426379574481247179593670729169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (685690580668429767658169244223494426379574481247179593670729169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (685690580668429767658169244223494426379574481247179593670729169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F00AtanP2 * (q11EdgeS003G039082F00AtanDown ^ 2)) = q11EdgeS003G039082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F00AtanDown ^ 2) 2 q11EdgeS003G039082F00AtanP2 q11EdgeS003G039082F00AtanP3 q11EdgeS003G039082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b0e65e122c3f9feb : q11EdgeS003G039082F00AtanP4 = N3.frac (604650261181107096853144168996894031249778067482429723353803812486263291675073800641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F00AtanP4_exact : (q11EdgeS003G039082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G039082F00AtanP4 = N3.frac (604650261181107096853144168996894031249778067482429723353803812486263291675073800641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b0e65e122c3f9feb
  have hBridge2 : q11EdgeS003G039082F00AtanP3 = N3.frac (685690580668429767658169244223494426379574481247179593670729169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8844bcfbb76dfed5
  have hBridge3 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29695321433 : Int) * (-29695321433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881812115009189173489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F00AtanDown ^ 2) = (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) := pow_two q11EdgeS003G039082F00AtanDown
  have hBridge10 : (q11EdgeS003G039082F00AtanDown ^ 2) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (685690580668429767658169244223494426379574481247179593670729169 : Int) * (881812115009189173489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (604650261181107096853144168996894031249778067482429723353803812486263291675073800641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F00AtanP3 * (q11EdgeS003G039082F00AtanDown ^ 2)) = N3.frac (604650261181107096853144168996894031249778067482429723353803812486263291675073800641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (604650261181107096853144168996894031249778067482429723353803812486263291675073800641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (604650261181107096853144168996894031249778067482429723353803812486263291675073800641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F00AtanP3 * (q11EdgeS003G039082F00AtanDown ^ 2)) = q11EdgeS003G039082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F00AtanDown ^ 2) 3 q11EdgeS003G039082F00AtanP3 q11EdgeS003G039082F00AtanP4 q11EdgeS003G039082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_29dc0d1e72ec5050 : q11EdgeS003G039082F00AtanP5 = N3.frac (533187925652970683267743259225141221851284085322596877844325829370723619839864618740863028285968748406449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F00AtanP5_exact : (q11EdgeS003G039082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G039082F00AtanP5 = N3.frac (533187925652970683267743259225141221851284085322596877844325829370723619839864618740863028285968748406449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_29dc0d1e72ec5050
  have hBridge2 : q11EdgeS003G039082F00AtanP4 = N3.frac (604650261181107096853144168996894031249778067482429723353803812486263291675073800641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b0e65e122c3f9feb
  have hBridge3 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29695321433 : Int) * (-29695321433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881812115009189173489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F00AtanDown ^ 2) = (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) := pow_two q11EdgeS003G039082F00AtanDown
  have hBridge10 : (q11EdgeS003G039082F00AtanDown ^ 2) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (604650261181107096853144168996894031249778067482429723353803812486263291675073800641 : Int) * (881812115009189173489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (533187925652970683267743259225141221851284085322596877844325829370723619839864618740863028285968748406449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F00AtanP4 * (q11EdgeS003G039082F00AtanDown ^ 2)) = N3.frac (533187925652970683267743259225141221851284085322596877844325829370723619839864618740863028285968748406449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (533187925652970683267743259225141221851284085322596877844325829370723619839864618740863028285968748406449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (533187925652970683267743259225141221851284085322596877844325829370723619839864618740863028285968748406449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F00AtanP4 * (q11EdgeS003G039082F00AtanDown ^ 2)) = q11EdgeS003G039082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F00AtanDown ^ 2) 4 q11EdgeS003G039082F00AtanP4 q11EdgeS003G039082F00AtanP5 q11EdgeS003G039082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e357e7e714d23117 : q11EdgeS003G039082F00AtanP6 = N3.frac (470171572417408390596388975911093204260895157142276497361755621589048164671778371805727662278037557956699353463174052147430561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F00AtanP6_exact : (q11EdgeS003G039082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G039082F00AtanP6 = N3.frac (470171572417408390596388975911093204260895157142276497361755621589048164671778371805727662278037557956699353463174052147430561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e357e7e714d23117
  have hBridge2 : q11EdgeS003G039082F00AtanP5 = N3.frac (533187925652970683267743259225141221851284085322596877844325829370723619839864618740863028285968748406449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_29dc0d1e72ec5050
  have hBridge3 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29695321433 : Int) * (-29695321433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881812115009189173489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F00AtanDown ^ 2) = (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanDown) := pow_two q11EdgeS003G039082F00AtanDown
  have hBridge10 : (q11EdgeS003G039082F00AtanDown ^ 2) = N3.frac (881812115009189173489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (533187925652970683267743259225141221851284085322596877844325829370723619839864618740863028285968748406449 : Int) * (881812115009189173489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (470171572417408390596388975911093204260895157142276497361755621589048164671778371805727662278037557956699353463174052147430561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F00AtanP5 * (q11EdgeS003G039082F00AtanDown ^ 2)) = N3.frac (470171572417408390596388975911093204260895157142276497361755621589048164671778371805727662278037557956699353463174052147430561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (470171572417408390596388975911093204260895157142276497361755621589048164671778371805727662278037557956699353463174052147430561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (470171572417408390596388975911093204260895157142276497361755621589048164671778371805727662278037557956699353463174052147430561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F00AtanP5 * (q11EdgeS003G039082F00AtanDown ^ 2)) = q11EdgeS003G039082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F00AtanDown ^ 2) 5 q11EdgeS003G039082F00AtanP5 q11EdgeS003G039082F00AtanP6 q11EdgeS003G039082F00AtanP5_exact hBridge19
def q11EdgeS003G039082F00AtanSeries : QI := ⟨((-1018475882688921250703173519222466704536957118980336466044862689543633909668381544928111413451193767872888063685536040076374643284635923932792906678423030337 : Rat) / (45045 * 2 ^ 507)), ((-1018475882671755728721528397250193180450253697317238910003340476857713747417053055102933239550493054624948217323011361090937915778221836538071137781945431487 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G039082F00AtanShifted : QI := ⟨((343813862678439971687728398146865233591656797024870439491977219119634683705731873545646118934821863091353200739905792016461518966765101806757643371655798085720461580252047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((343813862680077003435488435686828006150212201584564629728764201157437063765217390465946230962621197233186255577855801294921575302420765192603397792382727481176996822568049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G039082F00AtanPositive : QI := ⟨((2483502174729651625711602461269397391424181452459859998919646727391466397438969822987252737262462707977589724158210250268827108225378562860021574372975542067588252168172431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2483502174731288657468362125270095131666742236041380312435950228042794769529844186323317640968670768030355207054559939281104406424225506970880157853828778074988585233075313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G039082F00AtanValue : QI := ⟨((189635615061 : Rat) / 137438953472), ((758542460245 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2d20b9faf14618a4 : q11EdgeS003G039082F00AtanSeries.lo = N3.frac (-1018475882688921250703173519222466704536957118980336466044862689543633909668381544928111413451193767872888063685536040076374643284635923932792906678423030337) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb67c02794414df1 : q11EdgeS003G039082F00AtanSeries.hi = N3.frac (-1018475882671755728721528397250193180450253697317238910003340476857713747417053055102933239550493054624948217323011361090937915778221836538071137781945431487) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F00AtanSeries_exact : atser q11EdgeS003G039082F00AtanRatio = q11EdgeS003G039082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082F00AtanRatio q11EdgeS003G039082F00AtanDown q11EdgeS003G039082F00AtanUp q11EdgeS003G039082F00AtanH0 q11EdgeS003G039082F00AtanP6 q11EdgeS003G039082F00AtanSeries
    q11EdgeS003G039082F00AtanDown_exact q11EdgeS003G039082F00AtanUp_exact q11EdgeS003G039082F00AtanH0_exact q11EdgeS003G039082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F00AtanDown = N3.frac (-29695321433) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G039082F00AtanUp = N3.frac (-59390642865) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082F00AtanH0 = N3.frac (8729305740469938182142745781567326637944988496478650278178568405761749016165929082933514816520786017673068825767746315317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_44f8975c246ee171
  have hBridge7 : q11EdgeS003G039082F00AtanP6 = N3.frac (470171572417408390596388975911093204260895157142276497361755621589048164671778371805727662278037557956699353463174052147430561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e357e7e714d23117
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-29695321433 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29695321432 rfl
  have hBridge11 : q11EdgeS003G039082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-29695321433 : Int) * (8729305740469938182142745781567326637944988496478650278178568405761749016165929082933514816520786017673068825767746315317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-259219539850186890792368536672846571044279647974420908632507454580873506251318777380793637045052759520613797488705099837339686289261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanH0) = N3.frac (-259219539850186890792368536672846571044279647974420908632507454580873506251318777380793637045052759520613797488705099837339686289261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G039082F00AtanDown) = N3.frac (29695321433) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-29695321433) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (29695321433 : Int) * (470171572417408390596388975911093204260895157142276497361755621589048164671778371805727662278037557956699353463174052147430561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13961895971593979003590985208777606730949206883652946302518709664281499482447173694508467561805994299970553996832235206943054413942513913 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G039082F00AtanDown) * q11EdgeS003G039082F00AtanP6) = N3.frac (13961895971593979003590985208777606730949206883652946302518709664281499482447173694508467561805994299970553996832235206943054413942513913) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13961895971593979003590985208777606730949206883652946302518709664281499482447173694508467561805994299970553996832235206943054413942513913 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13961895971593979003590985208777606730949206883652946302518709664281499482447173694508467561805994299970553996832235206943054413942513913 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G039082F00AtanDown) * q11EdgeS003G039082F00AtanP6) / (13 : Rat)) = N3.frac (13961895971593979003590985208777606730949206883652946302518709664281499482447173694508467561805994299970553996832235206943054413942513913) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-259219539850186890792368536672846571044279647974420908632507454580873506251318777380793637045052759520613797488705099837339686289261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13961895971593979003590985208777606730949206883652946302518709664281499482447173694508467561805994299970553996832235206943054413942513913 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1018475882688921250703173519222466704536957118980336466044862689543633909668381544928111413451193767872888063685536040076374643284635923932792906678423030337 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanH0) - (((-q11EdgeS003G039082F00AtanDown) * q11EdgeS003G039082F00AtanP6) / (13 : Rat))) = N3.frac (-1018475882688921250703173519222466704536957118980336466044862689543633909668381544928111413451193767872888063685536040076374643284635923932792906678423030337) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-259219539850186890792368536672846571044279647974420908632507454580873506251318777380793637045052759520613797488705099837339686289261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13961895971593979003590985208777606730949206883652946302518709664281499482447173694508467561805994299970553996832235206943054413942513913 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1018475882688921153947234436076192209651429622151521820566858985828716033213723571457320000092280064929207860369995541280435445237245939817425818056801613247 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanH0) + (((-q11EdgeS003G039082F00AtanDown) * q11EdgeS003G039082F00AtanP6) / (13 : Rat))) = N3.frac (-1018475882688921153947234436076192209651429622151521820566858985828716033213723571457320000092280064929207860369995541280435445237245939817425818056801613247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-59390642865 : Int) * 549755813888 - (-29695321433 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G039082F00AtanUp - q11EdgeS003G039082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1018475882688921153947234436076192209651429622151521820566858985828716033213723571457320000092280064929207860369995541280435445237245939817425818056801613247 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1018475882671755728721528397250193180450253697317238910003340476857713747417053055102933239550493054624948217323011361090937915778221836538071137781945431487 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanH0) + (((-q11EdgeS003G039082F00AtanDown) * q11EdgeS003G039082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G039082F00AtanUp - q11EdgeS003G039082F00AtanDown)) = N3.frac (-1018475882671755728721528397250193180450253697317238910003340476857713747417053055102933239550493054624948217323011361090937915778221836538071137781945431487) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G039082F00AtanSeries.lo = N3.frac (-1018475882688921250703173519222466704536957118980336466044862689543633909668381544928111413451193767872888063685536040076374643284635923932792906678423030337) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d20b9faf14618a4
  have hBridge53 : q11EdgeS003G039082F00AtanSeries.hi = N3.frac (-1018475882671755728721528397250193180450253697317238910003340476857713747417053055102933239550493054624948217323011361090937915778221836538071137781945431487) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb67c02794414df1
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1018475882688921250703173519222466704536957118980336466044862689543633909668381544928111413451193767872888063685536040076374643284635923932792906678423030337 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1018475882688921250703173519222466704536957118980336466044862689543633909668381544928111413451193767872888063685536040076374643284635923932792906678423030337 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanH0) - (((-q11EdgeS003G039082F00AtanDown) * q11EdgeS003G039082F00AtanP6) / (13 : Rat))) = q11EdgeS003G039082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1018475882671755728721528397250193180450253697317238910003340476857713747417053055102933239550493054624948217323011361090937915778221836538071137781945431487 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1018475882671755728721528397250193180450253697317238910003340476857713747417053055102933239550493054624948217323011361090937915778221836538071137781945431487 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G039082F00AtanDown * q11EdgeS003G039082F00AtanH0) + (((-q11EdgeS003G039082F00AtanDown) * q11EdgeS003G039082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G039082F00AtanUp - q11EdgeS003G039082F00AtanDown)) = q11EdgeS003G039082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b7939918f2139c56 : q11EdgeS003G039082F00AtanShifted.lo = N3.frac (343813862678439971687728398146865233591656797024870439491977219119634683705731873545646118934821863091353200739905792016461518966765101806757643371655798085720461580252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c15771e85bb830dc : q11EdgeS003G039082F00AtanShifted.hi = N3.frac (343813862680077003435488435686828006150212201584564629728764201157437063765217390465946230962621197233186255577855801294921575302420765192603397792382727481176996822568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F00AtanShifted_exact : atanS q11EdgeS003G039082F00AtanReduced = q11EdgeS003G039082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082F00AtanReduced q11EdgeS003G039082F00AtanRatio q11EdgeS003G039082F00AtanIndex q11EdgeS003G039082F00AtanSeries q11EdgeS003G039082F00AtanShifted
    q11EdgeS003G039082F00AtanIndex_exact q11EdgeS003G039082F00AtanRatio_exact q11EdgeS003G039082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G039082F00AtanSeries.lo = N3.frac (-1018475882688921250703173519222466704536957118980336466044862689543633909668381544928111413451193767872888063685536040076374643284635923932792906678423030337) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d20b9faf14618a4
  have hBridge9 : q11EdgeS003G039082F00AtanSeries.hi = N3.frac (-1018475882671755728721528397250193180450253697317238910003340476857713747417053055102933239550493054624948217323011361090937915778221836538071137781945431487) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb67c02794414df1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1018475882688921250703173519222466704536957118980336466044862689543633909668381544928111413451193767872888063685536040076374643284635923932792906678423030337 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (343813862678439971687728398146865233591656797024870439491977219119634683705731873545646118934821863091353200739905792016461518966765101806757643371655798085720461580252047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G039082F00AtanSeries.lo) = N3.frac (343813862678439971687728398146865233591656797024870439491977219119634683705731873545646118934821863091353200739905792016461518966765101806757643371655798085720461580252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1018475882671755728721528397250193180450253697317238910003340476857713747417053055102933239550493054624948217323011361090937915778221836538071137781945431487 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (343813862680077003435488435686828006150212201584564629728764201157437063765217390465946230962621197233186255577855801294921575302420765192603397792382727481176996822568049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G039082F00AtanSeries.hi) = N3.frac (343813862680077003435488435686828006150212201584564629728764201157437063765217390465946230962621197233186255577855801294921575302420765192603397792382727481176996822568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G039082F00AtanShifted.lo = N3.frac (343813862678439971687728398146865233591656797024870439491977219119634683705731873545646118934821863091353200739905792016461518966765101806757643371655798085720461580252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b7939918f2139c56
  have hBridge21 : q11EdgeS003G039082F00AtanShifted.hi = N3.frac (343813862680077003435488435686828006150212201584564629728764201157437063765217390465946230962621197233186255577855801294921575302420765192603397792382727481176996822568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c15771e85bb830dc
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (343813862678439971687728398146865233591656797024870439491977219119634683705731873545646118934821863091353200739905792016461518966765101806757643371655798085720461580252047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (343813862678439971687728398146865233591656797024870439491977219119634683705731873545646118934821863091353200739905792016461518966765101806757643371655798085720461580252047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G039082F00AtanSeries.lo) = q11EdgeS003G039082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (343813862680077003435488435686828006150212201584564629728764201157437063765217390465946230962621197233186255577855801294921575302420765192603397792382727481176996822568049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (343813862680077003435488435686828006150212201584564629728764201157437063765217390465946230962621197233186255577855801294921575302420765192603397792382727481176996822568049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G039082F00AtanSeries.hi) = q11EdgeS003G039082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G039082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3ad4577eb18cfa41 : q11EdgeS003G039082F00AtanPositive.lo = N3.frac (2483502174729651625711602461269397391424181452459859998919646727391466397438969822987252737262462707977589724158210250268827108225378562860021574372975542067588252168172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17d35e96566aa51a : q11EdgeS003G039082F00AtanPositive.hi = N3.frac (2483502174731288657468362125270095131666742236041380312435950228042794769529844186323317640968670768030355207054559939281104406424225506970880157853828778074988585233075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F00AtanPositive_exact : atanP q11EdgeS003G039082F00AtanMagnitude = q11EdgeS003G039082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082F00AtanMagnitude q11EdgeS003G039082F00AtanReduced q11EdgeS003G039082F00AtanShifted q11EdgeS003G039082F00AtanPositive
    q11EdgeS003G039082F00AtanReduced_exact q11EdgeS003G039082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F00AtanMagnitude = N3.frac (14638902687498887889741) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (1 : Int) * 2830772015650000000000 < (14638902687498887889741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11808130671848887889740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082F00AtanShifted.lo = N3.frac (343813862678439971687728398146865233591656797024870439491977219119634683705731873545646118934821863091353200739905792016461518966765101806757643371655798085720461580252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b7939918f2139c56
  have hBridge24 : q11EdgeS003G039082F00AtanShifted.hi = N3.frac (343813862680077003435488435686828006150212201584564629728764201157437063765217390465946230962621197233186255577855801294921575302420765192603397792382727481176996822568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c15771e85bb830dc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (343813862680077003435488435686828006150212201584564629728764201157437063765217390465946230962621197233186255577855801294921575302420765192603397792382727481176996822568049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2483502174729651625711602461269397391424181452459859998919646727391466397438969822987252737262462707977589724158210250268827108225378562860021574372975542067588252168172431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082F00AtanShifted.hi) = N3.frac (2483502174729651625711602461269397391424181452459859998919646727391466397438969822987252737262462707977589724158210250268827108225378562860021574372975542067588252168172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (343813862678439971687728398146865233591656797024870439491977219119634683705731873545646118934821863091353200739905792016461518966765101806757643371655798085720461580252047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2483502174731288657468362125270095131666742236041380312435950228042794769529844186323317640968670768030355207054559939281104406424225506970880157853828778074988585233075313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082F00AtanShifted.lo) = N3.frac (2483502174731288657468362125270095131666742236041380312435950228042794769529844186323317640968670768030355207054559939281104406424225506970880157853828778074988585233075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082F00AtanPositive.lo = N3.frac (2483502174729651625711602461269397391424181452459859998919646727391466397438969822987252737262462707977589724158210250268827108225378562860021574372975542067588252168172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ad4577eb18cfa41
  have hBridge46 : q11EdgeS003G039082F00AtanPositive.hi = N3.frac (2483502174731288657468362125270095131666742236041380312435950228042794769529844186323317640968670768030355207054559939281104406424225506970880157853828778074988585233075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17d35e96566aa51a
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2483502174729651625711602461269397391424181452459859998919646727391466397438969822987252737262462707977589724158210250268827108225378562860021574372975542067588252168172431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2483502174729651625711602461269397391424181452459859998919646727391466397438969822987252737262462707977589724158210250268827108225378562860021574372975542067588252168172431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082F00AtanShifted.hi) = q11EdgeS003G039082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2483502174731288657468362125270095131666742236041380312435950228042794769529844186323317640968670768030355207054559939281104406424225506970880157853828778074988585233075313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2483502174731288657468362125270095131666742236041380312435950228042794769529844186323317640968670768030355207054559939281104406424225506970880157853828778074988585233075313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082F00AtanShifted.lo) = q11EdgeS003G039082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082F00AtanValue_exact : atanI q11EdgeS003G039082F00AtanArgument = q11EdgeS003G039082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082F00AtanArgument q11EdgeS003G039082F00AtanMagnitude q11EdgeS003G039082F00AtanPositive q11EdgeS003G039082F00AtanValue
    q11EdgeS003G039082F00AtanMagnitude_exact q11EdgeS003G039082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F00AtanArgument = N3.frac (14638902687498887889741) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (0 : Int) * 2830772015650000000000 ≤ (14638902687498887889741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14638902687498887889741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082F00AtanPositive.lo = N3.frac (2483502174729651625711602461269397391424181452459859998919646727391466397438969822987252737262462707977589724158210250268827108225378562860021574372975542067588252168172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ad4577eb18cfa41
  have hBridge10 : q11EdgeS003G039082F00AtanPositive.hi = N3.frac (2483502174731288657468362125270095131666742236041380312435950228042794769529844186323317640968670768030355207054559939281104406424225506970880157853828778074988585233075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17d35e96566aa51a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1517084920488 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2483502174729651625711602461269397391424181452459859998919646727391466397438969822987252737262462707977589724158210250268827108225378562860021574372975542067588252168172431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1073371133458727981445630686089283705798302261036441686947990390011064698795241862150352290377543189682765099731481862870174800464821112515709748970435751962030907857043456 rfl
  have hInt13 : (2483502174729651625711602461269397391424181452459859998919646727391466397438969822987252737262462707977589724158210250268827108225378562860021574372975542067588252168172431 : Int) * 1099511627776 < ((1517084920488 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 726554158688265555355445118275940950105001461668756719329778893141893636886503320036133321302392757080683272906774282132391011560440209873049815546940248037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G039082F00AtanPositive.lo) = N3.frac (1517084920488) 1099511627776 := root129_rdn_cert (1517084920488 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1517084920490 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2483502174731288657468362125270095131666742236041380312435950228042794769529844186323317640968670768030355207054559939281104406424225506970880157853828778074988585233075313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1073381292907557501270555655586887280234453645451959596259355721187586189857872680361386063844943792671450381493619509173165434052977910101475836306895142237953751030693887 rfl
  have hInt17 : (2483502174731288657468362125270095131666742236041380312435950228042794769529844186323317640968670768030355207054559939281104406424225506970880157853828778074988585233075313 : Int) * 1099511627776 ≤ (1517084920490 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 726543999239436035530520148778337375668850077253238810018413561965372145823872501825099547834992154091997991144636635829400377972283412287283728210480857762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G039082F00AtanPositive.hi) = N3.frac (1517084920490) 1099511627776 := root129_rup_cert (1517084920490 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082F00AtanValue.lo = N3.frac (189635615061) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G039082F00AtanValue.hi = N3.frac (758542460245) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1517084920488 : Int) * 137438953472 = (189635615061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082F00AtanPositive.lo) = q11EdgeS003G039082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1517084920490 : Int) * 549755813888 = (758542460245 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082F00AtanPositive.hi) = q11EdgeS003G039082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082F00 : EV := ⟨⟨((113796376627 : Rat) / 137438953472), ((227592753255 : Rat) / 274877906944)⟩, ⟨((2272191692969 : Rat) / 2199023255552), ((2272191692971 : Rat) / 2199023255552)⟩, ⟨((189635615061 : Rat) / 137438953472), ((758542460245 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G039082F00AtU_exact : edge q11EdgeS003G039082F00U q11EdgeS003G039082Y = q11EdgeS003G039082F00 := by
  refine q11Edge082_exact q11EdgeS003G039082F00U q11EdgeS003G039082Y q11EdgeS003G039082F00LogArgument q11EdgeS003G039082F00AtanArgument q11EdgeS003G039082F00LogValue q11EdgeS003G039082F00AtanValue q11EdgeS003G039082F00
    q11EdgeS003G039082F00LogArgument_exact q11EdgeS003G039082F00AtanArgument_exact q11EdgeS003G039082F00LogValue_exact q11EdgeS003G039082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F00U = N3.frac (14638902687498887889741) (5305610884788130045000) := rfl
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
  have hInt18 : (0 : Int) * 5305610884788130045000 ≤ (14638902687498887889741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14638902687498887889741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082F00LogValue.lo = N3.frac (2272191692969) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G039082F00LogValue.hi = N3.frac (2272191692971) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2272191692969 : Int) * (2199023255552 : Int) = (2272191692969 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F00LogValue.lo) = N3.frac (2272191692969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2272191692971 : Int) * (2199023255552 : Int) = (2272191692971 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F00LogValue.hi) = N3.frac (2272191692971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082F00AtanValue.lo = N3.frac (189635615061) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G039082F00AtanValue.hi = N3.frac (758542460245) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2272191692969 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (73168437417 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F00LogValue.lo) - (1 : Rat)) = N3.frac (73168437417) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14638902687498887889741 : Int) * (73168437417 : Int) * (11667161720558920925322244259840000 : Int) = (1071105635143815486817613554838997 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F00LogValue.lo) - (1 : Rat))) = N3.frac (1071105635143815486817613554838997) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1139371261773332121613500416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (189635615061 : Int) * (1139371261773332121613500416 : Int) = (838773737945710105788515625 : Int) * 1061122176957626009 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082F00AtanValue.lo) = N3.frac (838773737945710105788515625) (1139371261773332121613500416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1139371261773332121613500416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1071105635143815486817613554838997 : Int) * 1139371261773332121613500416 + (838773737945710105788515625 : Int) * 11667161720558920925322244259840000) * (11667161720558920925322244259840000 : Int) = (9660148711707886970092013554838997 : Int) * 11667161720558920925322244259840000 * 1139371261773332121613500416 := rfl
  have hBridge57 : ((q11EdgeS003G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F00AtanValue.lo)) = N3.frac (9660148711707886970092013554838997) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2272191692971 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (73168437419 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F00LogValue.hi) - (1 : Rat)) = N3.frac (73168437419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14638902687498887889741 : Int) * (73168437419 : Int) * (11667161720558920925322244259840000 : Int) = (1071105635173093292192611330618479 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F00LogValue.hi) - (1 : Rat))) = N3.frac (1071105635173093292192611330618479) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (758542460245 : Int) * (4557485047093328486454001664 : Int) = (3355094951787263504428515625 : Int) * 1061122176957626009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082F00AtanValue.hi) = N3.frac (3355094951787263504428515625) (4557485047093328486454001664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1071105635173093292192611330618479 : Int) * 4557485047093328486454001664 + (3355094951787263504428515625 : Int) * 11667161720558920925322244259840000) * (11667161720558920925322244259840000 : Int) = (9660148711748487863529611330618479 : Int) * 11667161720558920925322244259840000 * 4557485047093328486454001664 := rfl
  have hBridge77 : ((q11EdgeS003G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F00AtanValue.hi)) = N3.frac (9660148711748487863529611330618479) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11667161720558920925322244259840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (910371013016 : Int) * 11667161720558920925322244259840000 ≤ (9660148711707886970092013554838997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445795001838859109349906995740672 rfl
  have hInt80 : (9660148711707886970092013554838997 : Int) * 1099511627776 < ((910371013016 : Int)+1) * 11667161720558920925322244259840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10221366718720061815972337264099327 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F00AtanValue.lo))) = N3.frac (910371013016) 1099511627776 := root129_rdn_cert (910371013016 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11667161720558920925322244259840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((910371013020 : Int)-1) * 11667161720558920925322244259840000 < (9660148711748487863529611330618479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11085464272895143059838495258312703 rfl
  have hInt84 : (9660148711748487863529611330618479 : Int) * 1099511627776 ≤ (910371013020 : Int) * 11667161720558920925322244259840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581697447663777865483749001527296 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F00AtanValue.hi))) = N3.frac (910371013020) 1099511627776 := root129_rup_cert (910371013020 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082F00.g.lo = N3.frac (113796376627) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (910371013016 : Int) * 137438953472 = (113796376627 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F00AtanValue.lo))) = q11EdgeS003G039082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082F00.g.hi = N3.frac (227592753255) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (910371013020 : Int) * 274877906944 = (227592753255 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F00AtanValue.hi))) = q11EdgeS003G039082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082F00.l.lo = N3.frac (2272191692969) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2272191692969 : Int) * 2199023255552 = (2272191692969 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F00LogValue.lo) = q11EdgeS003G039082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082F00.l.hi = N3.frac (2272191692971) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2272191692971 : Int) * 2199023255552 = (2272191692971 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F00LogValue.hi) = q11EdgeS003G039082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082F00.a.lo = N3.frac (189635615061) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (189635615061 : Int) * 137438953472 = (189635615061 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G039082F00AtanValue.lo = q11EdgeS003G039082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082F00.a.hi = N3.frac (758542460245) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (758542460245 : Int) * 549755813888 = (758542460245 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G039082F00AtanValue.hi = q11EdgeS003G039082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082F00_exact : edge (q11EdgeS003G039082X + frequencyEdge 0) q11EdgeS003G039082Y = q11EdgeS003G039082F00 := by
  rw [q11EdgeS003G039082F00U_exact]
  exact q11EdgeS003G039082F00AtU_exact

end Li2Lean.P0.Q11Data
end
