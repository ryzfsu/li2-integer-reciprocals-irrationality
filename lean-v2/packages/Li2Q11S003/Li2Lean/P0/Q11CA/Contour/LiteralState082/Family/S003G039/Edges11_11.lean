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
def q11EdgeS003G039082F02U : Rat := ((25250124457075147979741 : Rat) / 5305610884788130045000)
def q11EdgeS003G039082F02LogArgument : Rat := ((645582055302371700376232876470133153746427081 : Rat) / 28149506860782284146139968527831702025000000)
def q11EdgeS003G039082F02AtanArgument : Rat := ((25250124457075147979741 : Rat) / 2830772015650000000000)
theorem q11EdgeS003G039082F02U_exact : q11EdgeS003G039082X + frequencyEdge 2 = q11EdgeS003G039082F02U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 2 + (5 : Int) * 5305610884788130045000) * (5305610884788130045000 : Int) = (25250124457075147979741 : Int) * 5305610884788130045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G039082X + frequencyEdge 2) = N3.frac (25250124457075147979741) (5305610884788130045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082F02U = N3.frac (25250124457075147979741) (5305610884788130045000) := rfl
  have hInt9 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25250124457075147979741 : Int) * 5305610884788130045000 = (25250124457075147979741 : Int) * 5305610884788130045000 := rfl
  have hBridge12 : (q11EdgeS003G039082X + frequencyEdge 2) = q11EdgeS003G039082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082F02LogArgument_exact : q11EdgeS003G039082F02U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082F02LogArgument := by
  have hBridge1 : q11EdgeS003G039082F02U = N3.frac (25250124457075147979741) (5305610884788130045000) := rfl
  have hInt2 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25250124457075147979741 : Int) * (25250124457075147979741 : Int) * (28149506860782284146139968527831702025000000 : Int) = (637568785097784536531310376470133153746427081 : Int) * 5305610884788130045000 * 5305610884788130045000 := rfl
  have hBridge6 : (q11EdgeS003G039082F02U * q11EdgeS003G039082F02U) = N3.frac (637568785097784536531310376470133153746427081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02U ^ 2) = (q11EdgeS003G039082F02U * q11EdgeS003G039082F02U) := pow_two q11EdgeS003G039082F02U
  have hBridge8 : (q11EdgeS003G039082F02U ^ 2) = N3.frac (637568785097784536531310376470133153746427081) (28149506860782284146139968527831702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((637568785097784536531310376470133153746427081 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 28149506860782284146139968527831702025000000) * (28149506860782284146139968527831702025000000 : Int) = (645582055302371700376232876470133153746427081 : Int) * 28149506860782284146139968527831702025000000 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082F02U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (645582055302371700376232876470133153746427081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082F02LogArgument = N3.frac (645582055302371700376232876470133153746427081) (28149506860782284146139968527831702025000000) := rfl
  have hInt23 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (645582055302371700376232876470133153746427081 : Int) * 28149506860782284146139968527831702025000000 = (645582055302371700376232876470133153746427081 : Int) * 28149506860782284146139968527831702025000000 := rfl
  have hBridge26 : ((q11EdgeS003G039082F02U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082F02AtanArgument_exact : q11EdgeS003G039082F02U / q11EdgeS003G039082Y = q11EdgeS003G039082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G039082F02U = N3.frac (25250124457075147979741) (5305610884788130045000) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25250124457075147979741 : Int) * 1061122176957626009 * (2830772015650000000000 : Int) = (25250124457075147979741 : Int) * 5305610884788130045000 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082F02U / q11EdgeS003G039082Y) = N3.frac (25250124457075147979741) (2830772015650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082F02AtanArgument = N3.frac (25250124457075147979741) (2830772015650000000000) := rfl
  have hInt10 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25250124457075147979741 : Int) * 2830772015650000000000 = (25250124457075147979741 : Int) * 2830772015650000000000 := rfl
  have hBridge13 : (q11EdgeS003G039082F02U / q11EdgeS003G039082Y) = q11EdgeS003G039082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082F02LogK : Int := 5
def q11EdgeS003G039082F02LogDown : Rat := ((394003891879 : Rat) / 549755813888)
def q11EdgeS003G039082F02LogUp : Rat := ((788007783759 : Rat) / 1099511627776)
def q11EdgeS003G039082F02LogY : Rat := ((-155751922009 : Rat) / 943759705767)
theorem q11EdgeS003G039082F02LogK_exact : logRed q11EdgeS003G039082F02LogArgument = q11EdgeS003G039082F02LogK := by
  have hBridge1 : q11EdgeS003G039082F02LogArgument = N3.frac (645582055302371700376232876470133153746427081) (28149506860782284146139968527831702025000000) := rfl
  have hInt2 : (28149506860782284146139968527831702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11377780709711158056964171363766734236147321 : Int) * 645582055302371700376232876470133153746427081 + (-260938534080979587584130315784867554510860900 : Int) * 28149506860782284146139968527831702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082F02LogArgument.num = (645582055302371700376232876470133153746427081 : Int) ∧ q11EdgeS003G039082F02LogArgument.den = (28149506860782284146139968527831702025000000 : Nat) := N3.canonical hInt2 (11377780709711158056964171363766734236147321) (-260938534080979587584130315784867554510860900) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 645582055302371700376232876470133153746427081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (645582055302371700376232876470133153746427081 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 645582055302371700376232876470133153746427081 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28149506860782284146139968527831702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28149506860782284146139968527831702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28149506860782284146139968527831702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (450392109772516546338239496445307232400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (645582055302371700376232876470133153746427081 : Int) * 1 * (450392109772516546338239496445307232400000000 : Int) = (645582055302371700376232876470133153746427081 : Int) * 28149506860782284146139968527831702025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082F02LogArgument / pow2z (4 : Int)) = N3.frac (645582055302371700376232876470133153746427081) (450392109772516546338239496445307232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (450392109772516546338239496445307232400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450392109772516546338239496445307232399999999 rfl
  have hInt41 : (4 : Int) * 450392109772516546338239496445307232400000000 < (645582055302371700376232876470133153746427081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135177726817048915775740643629170531639281242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G039082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G039082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 645582055302371700376232876470133153746427081 : Int) - (Nat.log2 28149506860782284146139968527831702025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G039082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G039082F02LogDown_exact : rdn (q11EdgeS003G039082F02LogArgument / pow2z q11EdgeS003G039082F02LogK) = q11EdgeS003G039082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G039082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G039082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F02LogArgument = N3.frac (645582055302371700376232876470133153746427081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (900784219545033092676478992890614464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (645582055302371700376232876470133153746427081 : Int) * 1 * (900784219545033092676478992890614464800000000 : Int) = (645582055302371700376232876470133153746427081 : Int) * 28149506860782284146139968527831702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F02LogArgument / pow2z q11EdgeS003G039082F02LogK) = N3.frac (645582055302371700376232876470133153746427081) (900784219545033092676478992890614464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (900784219545033092676478992890614464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (788007783758 : Int) * 900784219545033092676478992890614464800000000 ≤ (645582055302371700376232876470133153746427081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 625125717307929947945890397333209855998201856 rfl
  have hInt18 : (645582055302371700376232876470133153746427081 : Int) * 1099511627776 < ((788007783758 : Int)+1) * 900784219545033092676478992890614464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275658502237103144730588595557404608801798143 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082F02LogArgument / pow2z q11EdgeS003G039082F02LogK)) = N3.frac (788007783758) 1099511627776 := root129_rdn_cert (788007783758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082F02LogDown = N3.frac (394003891879) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788007783758 : Int) * 549755813888 = (394003891879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082F02LogArgument / pow2z q11EdgeS003G039082F02LogK)) = q11EdgeS003G039082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082F02LogUp_exact : rup (q11EdgeS003G039082F02LogArgument / pow2z q11EdgeS003G039082F02LogK) = q11EdgeS003G039082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G039082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G039082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F02LogArgument = N3.frac (645582055302371700376232876470133153746427081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (900784219545033092676478992890614464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (645582055302371700376232876470133153746427081 : Int) * 1 * (900784219545033092676478992890614464800000000 : Int) = (645582055302371700376232876470133153746427081 : Int) * 28149506860782284146139968527831702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F02LogArgument / pow2z q11EdgeS003G039082F02LogK) = N3.frac (645582055302371700376232876470133153746427081) (900784219545033092676478992890614464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (900784219545033092676478992890614464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((788007783759 : Int)-1) * 900784219545033092676478992890614464800000000 < (645582055302371700376232876470133153746427081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625125717307929947945890397333209855998201855 rfl
  have hInt18 : (645582055302371700376232876470133153746427081 : Int) * 1099511627776 ≤ (788007783759 : Int) * 900784219545033092676478992890614464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 275658502237103144730588595557404608801798144 rfl
  have hBridge19 : (rup (q11EdgeS003G039082F02LogArgument / pow2z q11EdgeS003G039082F02LogK)) = N3.frac (788007783759) 1099511627776 := root129_rup_cert (788007783759 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082F02LogUp = N3.frac (788007783759) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788007783759 : Int) * 1099511627776 = (788007783759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082F02LogArgument / pow2z q11EdgeS003G039082F02LogK)) = q11EdgeS003G039082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082F02LogY_exact : logCoordinate q11EdgeS003G039082F02LogDown = q11EdgeS003G039082F02LogY := by
  have hBridge1 : q11EdgeS003G039082F02LogDown = N3.frac (394003891879) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((394003891879 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-155751922009 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082F02LogDown - (1 : Rat)) = N3.frac (-155751922009) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((394003891879 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (943759705767 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082F02LogDown + (1 : Rat)) = N3.frac (943759705767) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-155751922009 : Int) * 549755813888 * (943759705767 : Int) = (-155751922009 : Int) * 549755813888 * (943759705767 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082F02LogDown - (1 : Rat)) / (q11EdgeS003G039082F02LogDown + (1 : Rat))) = N3.frac (-155751922009) (943759705767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082F02LogDown = ((q11EdgeS003G039082F02LogDown - (1 : Rat)) / (q11EdgeS003G039082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082F02LogDown = N3.frac (-155751922009) (943759705767) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hInt23 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-155751922009 : Int) * 943759705767 = (-155751922009 : Int) * 943759705767 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082F02LogDown = q11EdgeS003G039082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082F02LogH0 : Rat := ((72601222217196931417344662052314775532432689638814161636421908341616829644073615807137457785323130183747162815707914446276 : Rat) / 71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955)
def q11EdgeS003G039082F02LogH1 : Rat := ((27370841458126911368911632858787159290827784418192304303114430575186287838822369899837574199686041 : Rat) / 80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595)
def q11EdgeS003G039082F02LogH2 : Rat := ((18496317105964721288665948480770623810623251101732376965101665102247806496 : Rat) / 90679279521986210684981886256788726552566774572956875462406854936853251355)
def q11EdgeS003G039082F02LogH3 : Rat := ((2971814466219210398777000208690450367496949839645 : Rat) / 20361754387689193346262484208290331222680864593039)
def q11EdgeS003G039082F02LogH4 : Rat := ((370956820570705078185404 : Rat) / 3265835401507852847880393)
def q11EdgeS003G039082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082F02LogP1 : Rat := ((24258661209497618596081 : Rat) / 890682382229414413058289)
def q11EdgeS003G039082F02LogP2 : Rat := ((588482643677184463548502012511023625428558561 : Rat) / 793315106013864675828408475647675242442111607521)
def q11EdgeS003G039082F02LogP3 : Rat := ((14275801080634323771186196165081472197982658238537542372088313599441 : Rat) / 706591788483009433908949763039912154955065775893170458148624843663791569)
def q11EdgeS003G039082F02LogP4 : Rat := ((346311821909288055273698043698084950349528387776059711705018097682797187917669690206390721 : Rat) / 629348857429789349549131244575294661473540403577622137148945566154988329929808063668802743765441)
def q11EdgeS003G039082F02LogP5 : Rat := ((8401061160541293665899859829637440641340952514408616413771823972461321637724268055401463314473832034718165364401 : Rat) / 560549939588924874350810770840138777963206566810793144252928004765230444264757541789642249797662229257390899832476790449)
def q11EdgeS003G039082F02LogP6 : Rat := ((203798496493840126355941510835815755932096717551573373611598542201714535504984915792923478986175109529580592677370545319950225395512481 : Rat) / 499271955551617943286483397782139799034240296891546600383808264584846926206487951624152187380363010957109523963725521554623688895316581075481761)
theorem q11EdgeS003G039082F02LogH6_exact : hsum (q11EdgeS003G039082F02LogY ^ 2) 6 0 = q11EdgeS003G039082F02LogH6 := by
  have hBridge1 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hInt2 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155751922009 : Int) * (-155751922009 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 943759705767 * 943759705767 := rfl
  have hBridge6 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02LogY ^ 2) = (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) := pow_two q11EdgeS003G039082F02LogY
  have hBridge8 : (q11EdgeS003G039082F02LogY ^ 2) = N3.frac (24258661209497618596081) (890682382229414413058289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082F02LogH5_exact : hsum (q11EdgeS003G039082F02LogY ^ 2) 5 1 = q11EdgeS003G039082F02LogH5 := by
  have hBridge1 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hInt2 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155751922009 : Int) * (-155751922009 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 943759705767 * 943759705767 := rfl
  have hBridge6 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02LogY ^ 2) = (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) := pow_two q11EdgeS003G039082F02LogY
  have hBridge8 : (q11EdgeS003G039082F02LogY ^ 2) = N3.frac (24258661209497618596081) (890682382229414413058289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24258661209497618596081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 890682382229414413058289 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH6)) = q11EdgeS003G039082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F02LogY ^ 2) 5 0 q11EdgeS003G039082F02LogH6 q11EdgeS003G039082F02LogH5 q11EdgeS003G039082F02LogH6_exact hBridge32
theorem q11EdgeS003G039082F02LogH4_exact : hsum (q11EdgeS003G039082F02LogY ^ 2) 4 2 = q11EdgeS003G039082F02LogH4 := by
  have hBridge1 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hInt2 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155751922009 : Int) * (-155751922009 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 943759705767 * 943759705767 := rfl
  have hBridge6 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02LogY ^ 2) = (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) := pow_two q11EdgeS003G039082F02LogY
  have hBridge8 : (q11EdgeS003G039082F02LogY ^ 2) = N3.frac (24258661209497618596081) (890682382229414413058289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F02LogH4 = N3.frac (370956820570705078185404) (3265835401507852847880393) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9797506204523558543641179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24258661209497618596081 : Int) * (1 : Int) * (9797506204523558543641179 : Int) = (24258661209497618596081 : Int) * 890682382229414413058289 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH5) = N3.frac (24258661209497618596081) (9797506204523558543641179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9797506204523558543641179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3265835401507852847880393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9797506204523558543641179 + (24258661209497618596081 : Int) * 9) * (3265835401507852847880393 : Int) = (370956820570705078185404 : Int) * 9 * 9797506204523558543641179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH5)) = N3.frac (370956820570705078185404) (3265835401507852847880393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3265835401507852847880393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3265835401507852847880393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (370956820570705078185404 : Int) * 3265835401507852847880393 = (370956820570705078185404 : Int) * 3265835401507852847880393 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH5)) = q11EdgeS003G039082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F02LogY ^ 2) 4 1 q11EdgeS003G039082F02LogH5 q11EdgeS003G039082F02LogH4 q11EdgeS003G039082F02LogH5_exact hBridge32
theorem q11EdgeS003G039082F02LogH3_exact : hsum (q11EdgeS003G039082F02LogY ^ 2) 3 3 = q11EdgeS003G039082F02LogH3 := by
  have hBridge1 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hInt2 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155751922009 : Int) * (-155751922009 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 943759705767 * 943759705767 := rfl
  have hBridge6 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02LogY ^ 2) = (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) := pow_two q11EdgeS003G039082F02LogY
  have hBridge8 : (q11EdgeS003G039082F02LogY ^ 2) = N3.frac (24258661209497618596081) (890682382229414413058289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F02LogH3 = N3.frac (2971814466219210398777000208690450367496949839645) (20361754387689193346262484208290331222680864593039) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F02LogH4 = N3.frac (370956820570705078185404) (3265835401507852847880393) := rfl
  have hInt19 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3265835401507852847880393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2908822055384170478037497744041475888954409227577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24258661209497618596081 : Int) * (370956820570705078185404 : Int) * (2908822055384170478037497744041475888954409227577 : Int) = (8998915833577131534214637806996354077505801724 : Int) * 890682382229414413058289 * 3265835401507852847880393 := rfl
  have hBridge23 : ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH4) = N3.frac (8998915833577131534214637806996354077505801724) (2908822055384170478037497744041475888954409227577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2908822055384170478037497744041475888954409227577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20361754387689193346262484208290331222680864593039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2908822055384170478037497744041475888954409227577 + (8998915833577131534214637806996354077505801724 : Int) * 7) * (20361754387689193346262484208290331222680864593039 : Int) = (2971814466219210398777000208690450367496949839645 : Int) * 7 * 2908822055384170478037497744041475888954409227577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH4)) = N3.frac (2971814466219210398777000208690450367496949839645) (20361754387689193346262484208290331222680864593039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20361754387689193346262484208290331222680864593039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20361754387689193346262484208290331222680864593039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2971814466219210398777000208690450367496949839645 : Int) * 20361754387689193346262484208290331222680864593039 = (2971814466219210398777000208690450367496949839645 : Int) * 20361754387689193346262484208290331222680864593039 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH4)) = q11EdgeS003G039082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F02LogY ^ 2) 3 2 q11EdgeS003G039082F02LogH4 q11EdgeS003G039082F02LogH3 q11EdgeS003G039082F02LogH4_exact hBridge32
theorem q11EdgeS003G039082F02LogH2_exact : hsum (q11EdgeS003G039082F02LogY ^ 2) 2 4 = q11EdgeS003G039082F02LogH2 := by
  have hBridge1 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hInt2 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155751922009 : Int) * (-155751922009 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 943759705767 * 943759705767 := rfl
  have hBridge6 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02LogY ^ 2) = (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) := pow_two q11EdgeS003G039082F02LogY
  have hBridge8 : (q11EdgeS003G039082F02LogY ^ 2) = N3.frac (24258661209497618596081) (890682382229414413058289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F02LogH2 = N3.frac (18496317105964721288665948480770623810623251101732376965101665102247806496) (90679279521986210684981886256788726552566774572956875462406854936853251355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F02LogH3 = N3.frac (2971814466219210398777000208690450367496949839645) (20361754387689193346262484208290331222680864593039) := rfl
  have hInt19 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20361754387689193346262484208290331222680864593039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18135855904397242136996377251357745310513354914591375092481370987370650271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24258661209497618596081 : Int) * (2971814466219210398777000208690450367496949839645 : Int) * (18135855904397242136996377251357745310513354914591375092481370987370650271 : Int) = (72092240313495830333914245882575700021979237428200374524058822975431245 : Int) * 890682382229414413058289 * 20361754387689193346262484208290331222680864593039 := rfl
  have hBridge23 : ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH3) = N3.frac (72092240313495830333914245882575700021979237428200374524058822975431245) (18135855904397242136996377251357745310513354914591375092481370987370650271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18135855904397242136996377251357745310513354914591375092481370987370650271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90679279521986210684981886256788726552566774572956875462406854936853251355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18135855904397242136996377251357745310513354914591375092481370987370650271 + (72092240313495830333914245882575700021979237428200374524058822975431245 : Int) * 5) * (90679279521986210684981886256788726552566774572956875462406854936853251355 : Int) = (18496317105964721288665948480770623810623251101732376965101665102247806496 : Int) * 5 * 18135855904397242136996377251357745310513354914591375092481370987370650271 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH3)) = N3.frac (18496317105964721288665948480770623810623251101732376965101665102247806496) (90679279521986210684981886256788726552566774572956875462406854936853251355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90679279521986210684981886256788726552566774572956875462406854936853251355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90679279521986210684981886256788726552566774572956875462406854936853251355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18496317105964721288665948480770623810623251101732376965101665102247806496 : Int) * 90679279521986210684981886256788726552566774572956875462406854936853251355 = (18496317105964721288665948480770623810623251101732376965101665102247806496 : Int) * 90679279521986210684981886256788726552566774572956875462406854936853251355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH3)) = q11EdgeS003G039082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F02LogY ^ 2) 2 3 q11EdgeS003G039082F02LogH3 q11EdgeS003G039082F02LogH2 q11EdgeS003G039082F02LogH3_exact hBridge32
theorem q11EdgeS003G039082F02LogH1_exact : hsum (q11EdgeS003G039082F02LogY ^ 2) 1 5 = q11EdgeS003G039082F02LogH1 := by
  have hBridge1 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hInt2 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155751922009 : Int) * (-155751922009 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 943759705767 * 943759705767 := rfl
  have hBridge6 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02LogY ^ 2) = (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) := pow_two q11EdgeS003G039082F02LogY
  have hBridge8 : (q11EdgeS003G039082F02LogY ^ 2) = N3.frac (24258661209497618596081) (890682382229414413058289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F02LogH1 = N3.frac (27370841458126911368911632858787159290827784418192304303114430575186287838822369899837574199686041) (80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F02LogH2 = N3.frac (18496317105964721288665948480770623810623251101732376965101665102247806496) (90679279521986210684981886256788726552566774572956875462406854936853251355) := rfl
  have hInt19 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90679279521986210684981886256788726552566774572956875462406854936853251355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24258661209497618596081 : Int) * (18496317105964721288665948480770623810623251101732376965101665102247806496 : Int) * (80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595 : Int) = (448695890297033638198796285288443216681889376260690658409536911889564836269469398449901271942176 : Int) * 890682382229414413058289 * 90679279521986210684981886256788726552566774572956875462406854936853251355 := rfl
  have hBridge23 : ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH2) = N3.frac (448695890297033638198796285288443216681889376260690658409536911889564836269469398449901271942176) (80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595 + (448695890297033638198796285288443216681889376260690658409536911889564836269469398449901271942176 : Int) * 3) * (80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595 : Int) = (27370841458126911368911632858787159290827784418192304303114430575186287838822369899837574199686041 : Int) * 3 * 80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH2)) = N3.frac (27370841458126911368911632858787159290827784418192304303114430575186287838822369899837574199686041) (80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27370841458126911368911632858787159290827784418192304303114430575186287838822369899837574199686041 : Int) * 80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595 = (27370841458126911368911632858787159290827784418192304303114430575186287838822369899837574199686041 : Int) * 80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH2)) = q11EdgeS003G039082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F02LogY ^ 2) 1 4 q11EdgeS003G039082F02LogH2 q11EdgeS003G039082F02LogH1 q11EdgeS003G039082F02LogH2_exact hBridge32
theorem q11EdgeS003G039082F02LogH0_exact : hsum (q11EdgeS003G039082F02LogY ^ 2) 0 6 = q11EdgeS003G039082F02LogH0 := by
  have hBridge1 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hInt2 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155751922009 : Int) * (-155751922009 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 943759705767 * 943759705767 := rfl
  have hBridge6 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02LogY ^ 2) = (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) := pow_two q11EdgeS003G039082F02LogY
  have hBridge8 : (q11EdgeS003G039082F02LogY ^ 2) = N3.frac (24258661209497618596081) (890682382229414413058289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F02LogH0 = N3.frac (72601222217196931417344662052314775532432689638814161636421908341616829644073615807137457785323130183747162815707914446276) (71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F02LogH1 = N3.frac (27370841458126911368911632858787159290827784418192304303114430575186287838822369899837574199686041) (80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595) := rfl
  have hInt19 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24258661209497618596081 : Int) * (27370841458126911368911632858787159290827784418192304303114430575186287838822369899837574199686041 : Int) * (71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955 : Int) = (663979969951572542323946461163632360487846898095708123962814396745589296763064610800035727956477429048664003873393005321 : Int) * 890682382229414413058289 * 80766436703489633192138509720496148222437685125794840934114680989890169007658701504163018783231595 := rfl
  have hBridge23 : ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH1) = N3.frac (663979969951572542323946461163632360487846898095708123962814396745589296763064610800035727956477429048664003873393005321) (71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955 + (663979969951572542323946461163632360487846898095708123962814396745589296763064610800035727956477429048664003873393005321 : Int) * 1) * (71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955 : Int) = (72601222217196931417344662052314775532432689638814161636421908341616829644073615807137457785323130183747162815707914446276 : Int) * 1 * 71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH1)) = N3.frac (72601222217196931417344662052314775532432689638814161636421908341616829644073615807137457785323130183747162815707914446276) (71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72601222217196931417344662052314775532432689638814161636421908341616829644073615807137457785323130183747162815707914446276 : Int) * 71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955 = (72601222217196931417344662052314775532432689638814161636421908341616829644073615807137457785323130183747162815707914446276 : Int) * 71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082F02LogY ^ 2) * q11EdgeS003G039082F02LogH1)) = q11EdgeS003G039082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F02LogY ^ 2) 0 5 q11EdgeS003G039082F02LogH1 q11EdgeS003G039082F02LogH0 q11EdgeS003G039082F02LogH1_exact hBridge32
theorem q11EdgeS003G039082F02LogP0_exact : (q11EdgeS003G039082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082F02LogP0 := by
  have hBridge1 : q11EdgeS003G039082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082F02LogP1_exact : (q11EdgeS003G039082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082F02LogP1 := by
  have hBridge1 : q11EdgeS003G039082F02LogP1 = N3.frac (24258661209497618596081) (890682382229414413058289) := rfl
  have hBridge2 : q11EdgeS003G039082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hInt4 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155751922009 : Int) * (-155751922009 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 943759705767 * 943759705767 := rfl
  have hBridge8 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F02LogY ^ 2) = (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) := pow_two q11EdgeS003G039082F02LogY
  have hBridge10 : (q11EdgeS003G039082F02LogY ^ 2) = N3.frac (24258661209497618596081) (890682382229414413058289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24258661209497618596081 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 1 * 890682382229414413058289 := rfl
  have hBridge15 : (q11EdgeS003G039082F02LogP0 * (q11EdgeS003G039082F02LogY ^ 2)) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24258661209497618596081 : Int) * 890682382229414413058289 = (24258661209497618596081 : Int) * 890682382229414413058289 := rfl
  have hBridge19 : (q11EdgeS003G039082F02LogP0 * (q11EdgeS003G039082F02LogY ^ 2)) = q11EdgeS003G039082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F02LogY ^ 2) 0 q11EdgeS003G039082F02LogP0 q11EdgeS003G039082F02LogP1 q11EdgeS003G039082F02LogP0_exact hBridge19
theorem q11EdgeS003G039082F02LogP2_exact : (q11EdgeS003G039082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082F02LogP2 := by
  have hBridge1 : q11EdgeS003G039082F02LogP2 = N3.frac (588482643677184463548502012511023625428558561) (793315106013864675828408475647675242442111607521) := rfl
  have hBridge2 : q11EdgeS003G039082F02LogP1 = N3.frac (24258661209497618596081) (890682382229414413058289) := rfl
  have hBridge3 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hInt4 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155751922009 : Int) * (-155751922009 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 943759705767 * 943759705767 := rfl
  have hBridge8 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F02LogY ^ 2) = (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) := pow_two q11EdgeS003G039082F02LogY
  have hBridge10 : (q11EdgeS003G039082F02LogY ^ 2) = N3.frac (24258661209497618596081) (890682382229414413058289) := hBridge9.trans hBridge8
  have hInt11 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (793315106013864675828408475647675242442111607521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24258661209497618596081 : Int) * (24258661209497618596081 : Int) * (793315106013864675828408475647675242442111607521 : Int) = (588482643677184463548502012511023625428558561 : Int) * 890682382229414413058289 * 890682382229414413058289 := rfl
  have hBridge15 : (q11EdgeS003G039082F02LogP1 * (q11EdgeS003G039082F02LogY ^ 2)) = N3.frac (588482643677184463548502012511023625428558561) (793315106013864675828408475647675242442111607521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (793315106013864675828408475647675242442111607521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (793315106013864675828408475647675242442111607521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (588482643677184463548502012511023625428558561 : Int) * 793315106013864675828408475647675242442111607521 = (588482643677184463548502012511023625428558561 : Int) * 793315106013864675828408475647675242442111607521 := rfl
  have hBridge19 : (q11EdgeS003G039082F02LogP1 * (q11EdgeS003G039082F02LogY ^ 2)) = q11EdgeS003G039082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F02LogY ^ 2) 1 q11EdgeS003G039082F02LogP1 q11EdgeS003G039082F02LogP2 q11EdgeS003G039082F02LogP1_exact hBridge19
theorem q11EdgeS003G039082F02LogP3_exact : (q11EdgeS003G039082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082F02LogP3 := by
  have hBridge1 : q11EdgeS003G039082F02LogP3 = N3.frac (14275801080634323771186196165081472197982658238537542372088313599441) (706591788483009433908949763039912154955065775893170458148624843663791569) := rfl
  have hBridge2 : q11EdgeS003G039082F02LogP2 = N3.frac (588482643677184463548502012511023625428558561) (793315106013864675828408475647675242442111607521) := rfl
  have hBridge3 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hInt4 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155751922009 : Int) * (-155751922009 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 943759705767 * 943759705767 := rfl
  have hBridge8 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F02LogY ^ 2) = (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) := pow_two q11EdgeS003G039082F02LogY
  have hBridge10 : (q11EdgeS003G039082F02LogY ^ 2) = N3.frac (24258661209497618596081) (890682382229414413058289) := hBridge9.trans hBridge8
  have hInt11 : (793315106013864675828408475647675242442111607521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (706591788483009433908949763039912154955065775893170458148624843663791569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (588482643677184463548502012511023625428558561 : Int) * (24258661209497618596081 : Int) * (706591788483009433908949763039912154955065775893170458148624843663791569 : Int) = (14275801080634323771186196165081472197982658238537542372088313599441 : Int) * 793315106013864675828408475647675242442111607521 * 890682382229414413058289 := rfl
  have hBridge15 : (q11EdgeS003G039082F02LogP2 * (q11EdgeS003G039082F02LogY ^ 2)) = N3.frac (14275801080634323771186196165081472197982658238537542372088313599441) (706591788483009433908949763039912154955065775893170458148624843663791569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (706591788483009433908949763039912154955065775893170458148624843663791569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (706591788483009433908949763039912154955065775893170458148624843663791569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14275801080634323771186196165081472197982658238537542372088313599441 : Int) * 706591788483009433908949763039912154955065775893170458148624843663791569 = (14275801080634323771186196165081472197982658238537542372088313599441 : Int) * 706591788483009433908949763039912154955065775893170458148624843663791569 := rfl
  have hBridge19 : (q11EdgeS003G039082F02LogP2 * (q11EdgeS003G039082F02LogY ^ 2)) = q11EdgeS003G039082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F02LogY ^ 2) 2 q11EdgeS003G039082F02LogP2 q11EdgeS003G039082F02LogP3 q11EdgeS003G039082F02LogP2_exact hBridge19
theorem q11EdgeS003G039082F02LogP4_exact : (q11EdgeS003G039082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082F02LogP4 := by
  have hBridge1 : q11EdgeS003G039082F02LogP4 = N3.frac (346311821909288055273698043698084950349528387776059711705018097682797187917669690206390721) (629348857429789349549131244575294661473540403577622137148945566154988329929808063668802743765441) := rfl
  have hBridge2 : q11EdgeS003G039082F02LogP3 = N3.frac (14275801080634323771186196165081472197982658238537542372088313599441) (706591788483009433908949763039912154955065775893170458148624843663791569) := rfl
  have hBridge3 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hInt4 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155751922009 : Int) * (-155751922009 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 943759705767 * 943759705767 := rfl
  have hBridge8 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F02LogY ^ 2) = (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) := pow_two q11EdgeS003G039082F02LogY
  have hBridge10 : (q11EdgeS003G039082F02LogY ^ 2) = N3.frac (24258661209497618596081) (890682382229414413058289) := hBridge9.trans hBridge8
  have hInt11 : (706591788483009433908949763039912154955065775893170458148624843663791569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (629348857429789349549131244575294661473540403577622137148945566154988329929808063668802743765441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14275801080634323771186196165081472197982658238537542372088313599441 : Int) * (24258661209497618596081 : Int) * (629348857429789349549131244575294661473540403577622137148945566154988329929808063668802743765441 : Int) = (346311821909288055273698043698084950349528387776059711705018097682797187917669690206390721 : Int) * 706591788483009433908949763039912154955065775893170458148624843663791569 * 890682382229414413058289 := rfl
  have hBridge15 : (q11EdgeS003G039082F02LogP3 * (q11EdgeS003G039082F02LogY ^ 2)) = N3.frac (346311821909288055273698043698084950349528387776059711705018097682797187917669690206390721) (629348857429789349549131244575294661473540403577622137148945566154988329929808063668802743765441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (629348857429789349549131244575294661473540403577622137148945566154988329929808063668802743765441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (629348857429789349549131244575294661473540403577622137148945566154988329929808063668802743765441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (346311821909288055273698043698084950349528387776059711705018097682797187917669690206390721 : Int) * 629348857429789349549131244575294661473540403577622137148945566154988329929808063668802743765441 = (346311821909288055273698043698084950349528387776059711705018097682797187917669690206390721 : Int) * 629348857429789349549131244575294661473540403577622137148945566154988329929808063668802743765441 := rfl
  have hBridge19 : (q11EdgeS003G039082F02LogP3 * (q11EdgeS003G039082F02LogY ^ 2)) = q11EdgeS003G039082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F02LogY ^ 2) 3 q11EdgeS003G039082F02LogP3 q11EdgeS003G039082F02LogP4 q11EdgeS003G039082F02LogP3_exact hBridge19
theorem q11EdgeS003G039082F02LogP5_exact : (q11EdgeS003G039082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082F02LogP5 := by
  have hBridge1 : q11EdgeS003G039082F02LogP5 = N3.frac (8401061160541293665899859829637440641340952514408616413771823972461321637724268055401463314473832034718165364401) (560549939588924874350810770840138777963206566810793144252928004765230444264757541789642249797662229257390899832476790449) := rfl
  have hBridge2 : q11EdgeS003G039082F02LogP4 = N3.frac (346311821909288055273698043698084950349528387776059711705018097682797187917669690206390721) (629348857429789349549131244575294661473540403577622137148945566154988329929808063668802743765441) := rfl
  have hBridge3 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hInt4 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155751922009 : Int) * (-155751922009 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 943759705767 * 943759705767 := rfl
  have hBridge8 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F02LogY ^ 2) = (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) := pow_two q11EdgeS003G039082F02LogY
  have hBridge10 : (q11EdgeS003G039082F02LogY ^ 2) = N3.frac (24258661209497618596081) (890682382229414413058289) := hBridge9.trans hBridge8
  have hInt11 : (629348857429789349549131244575294661473540403577622137148945566154988329929808063668802743765441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (560549939588924874350810770840138777963206566810793144252928004765230444264757541789642249797662229257390899832476790449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346311821909288055273698043698084950349528387776059711705018097682797187917669690206390721 : Int) * (24258661209497618596081 : Int) * (560549939588924874350810770840138777963206566810793144252928004765230444264757541789642249797662229257390899832476790449 : Int) = (8401061160541293665899859829637440641340952514408616413771823972461321637724268055401463314473832034718165364401 : Int) * 629348857429789349549131244575294661473540403577622137148945566154988329929808063668802743765441 * 890682382229414413058289 := rfl
  have hBridge15 : (q11EdgeS003G039082F02LogP4 * (q11EdgeS003G039082F02LogY ^ 2)) = N3.frac (8401061160541293665899859829637440641340952514408616413771823972461321637724268055401463314473832034718165364401) (560549939588924874350810770840138777963206566810793144252928004765230444264757541789642249797662229257390899832476790449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (560549939588924874350810770840138777963206566810793144252928004765230444264757541789642249797662229257390899832476790449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (560549939588924874350810770840138777963206566810793144252928004765230444264757541789642249797662229257390899832476790449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8401061160541293665899859829637440641340952514408616413771823972461321637724268055401463314473832034718165364401 : Int) * 560549939588924874350810770840138777963206566810793144252928004765230444264757541789642249797662229257390899832476790449 = (8401061160541293665899859829637440641340952514408616413771823972461321637724268055401463314473832034718165364401 : Int) * 560549939588924874350810770840138777963206566810793144252928004765230444264757541789642249797662229257390899832476790449 := rfl
  have hBridge19 : (q11EdgeS003G039082F02LogP4 * (q11EdgeS003G039082F02LogY ^ 2)) = q11EdgeS003G039082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F02LogY ^ 2) 4 q11EdgeS003G039082F02LogP4 q11EdgeS003G039082F02LogP5 q11EdgeS003G039082F02LogP4_exact hBridge19
theorem q11EdgeS003G039082F02LogP6_exact : (q11EdgeS003G039082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082F02LogP6 := by
  have hBridge1 : q11EdgeS003G039082F02LogP6 = N3.frac (203798496493840126355941510835815755932096717551573373611598542201714535504984915792923478986175109529580592677370545319950225395512481) (499271955551617943286483397782139799034240296891546600383808264584846926206487951624152187380363010957109523963725521554623688895316581075481761) := rfl
  have hBridge2 : q11EdgeS003G039082F02LogP5 = N3.frac (8401061160541293665899859829637440641340952514408616413771823972461321637724268055401463314473832034718165364401) (560549939588924874350810770840138777963206566810793144252928004765230444264757541789642249797662229257390899832476790449) := rfl
  have hBridge3 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hInt4 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155751922009 : Int) * (-155751922009 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 943759705767 * 943759705767 := rfl
  have hBridge8 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F02LogY ^ 2) = (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) := pow_two q11EdgeS003G039082F02LogY
  have hBridge10 : (q11EdgeS003G039082F02LogY ^ 2) = N3.frac (24258661209497618596081) (890682382229414413058289) := hBridge9.trans hBridge8
  have hInt11 : (560549939588924874350810770840138777963206566810793144252928004765230444264757541789642249797662229257390899832476790449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (499271955551617943286483397782139799034240296891546600383808264584846926206487951624152187380363010957109523963725521554623688895316581075481761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8401061160541293665899859829637440641340952514408616413771823972461321637724268055401463314473832034718165364401 : Int) * (24258661209497618596081 : Int) * (499271955551617943286483397782139799034240296891546600383808264584846926206487951624152187380363010957109523963725521554623688895316581075481761 : Int) = (203798496493840126355941510835815755932096717551573373611598542201714535504984915792923478986175109529580592677370545319950225395512481 : Int) * 560549939588924874350810770840138777963206566810793144252928004765230444264757541789642249797662229257390899832476790449 * 890682382229414413058289 := rfl
  have hBridge15 : (q11EdgeS003G039082F02LogP5 * (q11EdgeS003G039082F02LogY ^ 2)) = N3.frac (203798496493840126355941510835815755932096717551573373611598542201714535504984915792923478986175109529580592677370545319950225395512481) (499271955551617943286483397782139799034240296891546600383808264584846926206487951624152187380363010957109523963725521554623688895316581075481761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (499271955551617943286483397782139799034240296891546600383808264584846926206487951624152187380363010957109523963725521554623688895316581075481761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (499271955551617943286483397782139799034240296891546600383808264584846926206487951624152187380363010957109523963725521554623688895316581075481761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203798496493840126355941510835815755932096717551573373611598542201714535504984915792923478986175109529580592677370545319950225395512481 : Int) * 499271955551617943286483397782139799034240296891546600383808264584846926206487951624152187380363010957109523963725521554623688895316581075481761 = (203798496493840126355941510835815755932096717551573373611598542201714535504984915792923478986175109529580592677370545319950225395512481 : Int) * 499271955551617943286483397782139799034240296891546600383808264584846926206487951624152187380363010957109523963725521554623688895316581075481761 := rfl
  have hBridge19 : (q11EdgeS003G039082F02LogP5 * (q11EdgeS003G039082F02LogY ^ 2)) = q11EdgeS003G039082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F02LogY ^ 2) 5 q11EdgeS003G039082F02LogP5 q11EdgeS003G039082F02LogP6 q11EdgeS003G039082F02LogP5_exact hBridge19
def q11EdgeS003G039082F02LogPositive : QI := ⟨((1722177423787 : Rat) / 549755813888), ((3444354847881 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082F02LogPositive_exact : logPos q11EdgeS003G039082F02LogArgument q11EdgeS003G039082F02LogK = q11EdgeS003G039082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082F02LogArgument q11EdgeS003G039082F02LogK q11EdgeS003G039082F02LogDown q11EdgeS003G039082F02LogUp q11EdgeS003G039082F02LogY q11EdgeS003G039082F02LogH0 q11EdgeS003G039082F02LogP6 q11EdgeS003G039082F02LogPositive
    q11EdgeS003G039082F02LogDown_exact q11EdgeS003G039082F02LogUp_exact q11EdgeS003G039082F02LogY_exact q11EdgeS003G039082F02LogH0_exact q11EdgeS003G039082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F02LogDown = N3.frac (394003891879) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G039082F02LogUp = N3.frac (788007783759) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082F02LogY = N3.frac (-155751922009) (943759705767) := rfl
  have hBridge7 : q11EdgeS003G039082F02LogH0 = N3.frac (72601222217196931417344662052314775532432689638814161636421908341616829644073615807137457785323130183747162815707914446276) (71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955) := rfl
  have hBridge8 : q11EdgeS003G039082F02LogP6 = N3.frac (203798496493840126355941510835815755932096717551573373611598542201714535504984915792923478986175109529580592677370545319950225395512481) (499271955551617943286483397782139799034240296891546600383808264584846926206487951624152187380363010957109523963725521554623688895316581075481761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (394003891879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394003891878 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (943759705767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943759705766 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-155751922009 : Int) * 1 < (0 : Int) * 943759705767 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155751922008 rfl
  have hBridge16 : q11EdgeS003G039082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G039082F02LogY) = N3.frac (155751922009) (943759705767) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-155751922009) (943759705767))
  have hInt18 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67891470576949681758145872672334592348780355874133533557105662170035093108878144686829995288911647998611915265453547052608943663487485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-155751922009 : Int) * (72601222217196931417344662052314775532432689638814161636421908341616829644073615807137457785323130183747162815707914446276 : Int) * (67891470576949681758145872672334592348780355874133533557105662170035093108878144686829995288911647998611915265453547052608943663487485 : Int) = (-11307779900530934520708387633844592796645797726666685682440704881842450979685593038247902910522178037242741942247163930960423972488484 : Int) * 943759705767 * 71937242247245358875020715591151143171944842740718453512459093944871240347310551196337422057366652754698498811834521440955 := rfl
  have hBridge22 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogH0) = N3.frac (-11307779900530934520708387633844592796645797726666685682440704881842450979685593038247902910522178037242741942247163930960423972488484) (67891470576949681758145872672334592348780355874133533557105662170035093108878144686829995288911647998611915265453547052608943663487485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67891470576949681758145872672334592348780355874133533557105662170035093108878144686829995288911647998611915265453547052608943663487485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67891470576949681758145872672334592348780355874133533557105662170035093108878144686829995288911647998611915265453547052608943663487485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11307779900530934520708387633844592796645797726666685682440704881842450979685593038247902910522178037242741942247163930960423972488484 : Int) * (67891470576949681758145872672334592348780355874133533557105662170035093108878144686829995288911647998611915265453547052608943663487485 : Int) = (-22615559801061869041416775267689185593291595453333371364881409763684901959371186076495805821044356074485483884494327861920847944976968 : Int) * 1 * 67891470576949681758145872672334592348780355874133533557105662170035093108878144686829995288911647998611915265453547052608943663487485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogH0)) = N3.frac (-22615559801061869041416775267689185593291595453333371364881409763684901959371186076495805821044356074485483884494327861920847944976968) (67891470576949681758145872672334592348780355874133533557105662170035093108878144686829995288911647998611915265453547052608943663487485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (499271955551617943286483397782139799034240296891546600383808264584846926206487951624152187380363010957109523963725521554623688895316581075481761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471192753869109652336849264479002677104215133352740744287792017055538021483369430711240398132920845734531881392799033803540269050252121820113067179135015687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155751922009 : Int) * (203798496493840126355941510835815755932096717551573373611598542201714535504984915792923478986175109529580592677370545319950225395512481 : Int) * (471192753869109652336849264479002677104215133352740744287792017055538021483369430711240398132920845734531881392799033803540269050252121820113067179135015687 : Int) = (31742007531460047309105307569465604021829307051937557521994714802819537480054072035300850093159696048668269149165813673866687457563831119298094329 : Int) * 943759705767 * 499271955551617943286483397782139799034240296891546600383808264584846926206487951624152187380363010957109523963725521554623688895316581075481761 := rfl
  have hBridge32 : ((-q11EdgeS003G039082F02LogY) * q11EdgeS003G039082F02LogP6) = N3.frac (31742007531460047309105307569465604021829307051937557521994714802819537480054072035300850093159696048668269149165813673866687457563831119298094329) (471192753869109652336849264479002677104215133352740744287792017055538021483369430711240398132920845734531881392799033803540269050252121820113067179135015687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (943759705767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-155751922009 : Int) * (-155751922009 : Int) * (890682382229414413058289 : Int) = (24258661209497618596081 : Int) * 943759705767 * 943759705767 := rfl
  have hBridge37 : (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) = N3.frac (24258661209497618596081) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G039082F02LogY ^ 2) = (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogY) := pow_two q11EdgeS003G039082F02LogY
  have hBridge39 : (q11EdgeS003G039082F02LogY ^ 2) = N3.frac (24258661209497618596081) (890682382229414413058289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 890682382229414413058289 - (24258661209497618596081 : Int) * 1) * (890682382229414413058289 : Int) = (866423721019916794462208 : Int) * 1 * 890682382229414413058289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G039082F02LogY ^ 2)) = N3.frac (866423721019916794462208) (890682382229414413058289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (471192753869109652336849264479002677104215133352740744287792017055538021483369430711240398132920845734531881392799033803540269050252121820113067179135015687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (890682382229414413058289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (458359329060739796601636762498153186497786577967714640688021288714944517350747034371279611224385224372468161291821603561557923150875879170601910595867377664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (866423721019916794462208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (31742007531460047309105307569465604021829307051937557521994714802819537480054072035300850093159696048668269149165813673866687457563831119298094329 : Int) * 890682382229414413058289 * (458359329060739796601636762498153186497786577967714640688021288714944517350747034371279611224385224372468161291821603561557923150875879170601910595867377664 : Int) = (31742007531460047309105307569465604021829307051937557521994714802819537480054072035300850093159696048668269149165813673866687457563831119298094329 : Int) * 471192753869109652336849264479002677104215133352740744287792017055538021483369430711240398132920845734531881392799033803540269050252121820113067179135015687 * (866423721019916794462208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G039082F02LogY) * q11EdgeS003G039082F02LogP6) / ((1 : Rat) - (q11EdgeS003G039082F02LogY ^ 2))) = N3.frac (31742007531460047309105307569465604021829307051937557521994714802819537480054072035300850093159696048668269149165813673866687457563831119298094329) (458359329060739796601636762498153186497786577967714640688021288714944517350747034371279611224385224372468161291821603561557923150875879170601910595867377664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (458359329060739796601636762498153186497786577967714640688021288714944517350747034371279611224385224372468161291821603561557923150875879170601910595867377664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (229179664530369898300818381249076593248893288983857320344010644357472258675373517185639805612192612186234080645910801780778961575437939585300955297933688832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (31742007531460047309105307569465604021829307051937557521994714802819537480054072035300850093159696048668269149165813673866687457563831119298094329 : Int) * (229179664530369898300818381249076593248893288983857320344010644357472258675373517185639805612192612186234080645910801780778961575437939585300955297933688832 : Int) = (31742007531460047309105307569465604021829307051937557521994714802819537480054072035300850093159696048668269149165813673866687457563831119298094329 : Int) * 1 * 458359329060739796601636762498153186497786577967714640688021288714944517350747034371279611224385224372468161291821603561557923150875879170601910595867377664 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G039082F02LogY) * q11EdgeS003G039082F02LogP6) / ((1 : Rat) - (q11EdgeS003G039082F02LogY ^ 2)))) = N3.frac (31742007531460047309105307569465604021829307051937557521994714802819537480054072035300850093159696048668269149165813673866687457563831119298094329) (229179664530369898300818381249076593248893288983857320344010644357472258675373517185639805612192612186234080645910801780778961575437939585300955297933688832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G039082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G039082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G039082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G039082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((788007783759 : Int) * 549755813888 - (394003891879 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G039082F02LogUp - q11EdgeS003G039082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (788007783758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (394003891879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (788007783758 : Int) = (1 : Int) * 1099511627776 * (394003891879 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G039082F02LogUp - q11EdgeS003G039082F02LogDown) / q11EdgeS003G039082F02LogDown) = N3.frac (1) (788007783758) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (67891470576949681758145872672334592348780355874133533557105662170035093108878144686829995288911647998611915265453547052608943663487485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (229179664530369898300818381249076593248893288983857320344010644357472258675373517185639805612192612186234080645910801780778961575437939585300955297933688832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22615559801061869041416775267689185593291595453333371364881409763684901959371186076495805821044356074485483884494327861920847944976968 : Int) * 229179664530369898300818381249076593248893288983857320344010644357472258675373517185639805612192612186234080645910801780778961575437939585300955297933688832 - (31742007531460047309105307569465604021829307051937557521994714802819537480054072035300850093159696048668269149165813673866687457563831119298094329 : Int) * 67891470576949681758145872672334592348780355874133533557105662170035093108878144686829995288911647998611915265453547052608943663487485) * (88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320 : Int) = (-29391986225897383573038940860106715914612240547086114797068307985875599516591393996624542985322302500693554222868116903198360976599934879791178320958525954681 : Int) * 67891470576949681758145872672334592348780355874133533557105662170035093108878144686829995288911647998611915265453547052608943663487485 * 229179664530369898300818381249076593248893288983857320344010644357472258675373517185639805612192612186234080645910801780778961575437939585300955297933688832 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F02LogY) * q11EdgeS003G039082F02LogP6) / ((1 : Rat) - (q11EdgeS003G039082F02LogY ^ 2))))) = N3.frac (-29391986225897383573038940860106715914612240547086114797068307985875599516591393996624542985322302500693554222868116903198360976599934879791178320958525954681) (88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G039082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1682933251270149437824536834352388160721281361747456900261766397049461738396049578027178290571101297220232411359322713577268604403373846823518138689126400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-29391986225897383573038940860106715914612240547086114797068307985875599516591393996624542985322302500693554222868116903198360976599934879791178320958525954681 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320) * (1682933251270149437824536834352388160721281361747456900261766397049461738396049578027178290571101297220232411359322713577268604403373846823518138689126400000000000000000000 : Int) = (5271994543506338342196856182926393430451673101763254422052990877617381086903024273049383005598029120765407917143549739008278986159482119231740109187900099979972987261413419 : Int) * 88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F02LogY) * q11EdgeS003G039082F02LogP6) / ((1 : Rat) - (q11EdgeS003G039082F02LogY ^ 2))))) + ((q11EdgeS003G039082F02LogK : Rat) * L2.lo)) = N3.frac (5271994543506338342196856182926393430451673101763254422052990877617381086903024273049383005598029120765407917143549739008278986159482119231740109187900099979972987261413419) (1682933251270149437824536834352388160721281361747456900261766397049461738396049578027178290571101297220232411359322713577268604403373846823518138689126400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (67891470576949681758145872672334592348780355874133533557105662170035093108878144686829995288911647998611915265453547052608943663487485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (229179664530369898300818381249076593248893288983857320344010644357472258675373517185639805612192612186234080645910801780778961575437939585300955297933688832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22615559801061869041416775267689185593291595453333371364881409763684901959371186076495805821044356074485483884494327861920847944976968 : Int) * 229179664530369898300818381249076593248893288983857320344010644357472258675373517185639805612192612186234080645910801780778961575437939585300955297933688832 + (31742007531460047309105307569465604021829307051937557521994714802819537480054072035300850093159696048668269149165813673866687457563831119298094329 : Int) * 67891470576949681758145872672334592348780355874133533557105662170035093108878144686829995288911647998611915265453547052608943663487485) * (88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320 : Int) = (-29391986201456037773814704432095629086123725450277548367076388693939669118420350136982907518140647928960588265393549658340684447722585537467028359098993321351 : Int) * 67891470576949681758145872672334592348780355874133533557105662170035093108878144686829995288911647998611915265453547052608943663487485 * 229179664530369898300818381249076593248893288983857320344010644357472258675373517185639805612192612186234080645910801780778961575437939585300955297933688832 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F02LogY) * q11EdgeS003G039082F02LogP6) / ((1 : Rat) - (q11EdgeS003G039082F02LogY ^ 2))))) = N3.frac (-29391986201456037773814704432095629086123725450277548367076388693939669118420350136982907518140647928960588265393549658340684447722585537467028359098993321351) (88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (788007783758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-29391986201456037773814704432095629086123725450277548367076388693939669118420350136982907518140647928960588265393549658340684447722585537467028359098993321351 : Int) * 788007783758 + (1 : Int) * 88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320) * (88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320 : Int) = (-29391986201344066581825451900413512873109303486204267040753197006657229169324647692410128024247876988156347779151948879027642728734494937334502850984961746311 : Int) * 88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320 * 788007783758 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F02LogY) * q11EdgeS003G039082F02LogP6) / ((1 : Rat) - (q11EdgeS003G039082F02LogY ^ 2))))) + ((q11EdgeS003G039082F02LogUp - q11EdgeS003G039082F02LogDown) / q11EdgeS003G039082F02LogDown)) = N3.frac (-29391986201344066581825451900413512873109303486204267040753197006657229169324647692410128024247876988156347779151948879027642728734494937334502850984961746311) (88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G039082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1682933251270149437824536834352388160721281361747456900261766397049461738396049578027178290571101297220232411359322713577268604403373846823518138689126400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-29391986201344066581825451900413512873109303486204267040753197006657229169324647692410128024247876988156347779151948879027642728734494937334502850984961746311 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320) * (1682933251270149437824536834352388160721281361747456900261766397049461738396049578027178290571101297220232411359322713577268604403373846823518138689126400000000000000000000 : Int) = (5271994543974655698147300591608533115047391722917778656792661260317582039221768299130516830118607877729510911481006228621415637257901656506762138511597805097612611646265301 : Int) * 88234170844192410845815076780894488400823916258785068332444098077626819590018804116471325160694155691700121048675658685599900206543606740340867789704470200320 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F02LogY) * q11EdgeS003G039082F02LogP6) / ((1 : Rat) - (q11EdgeS003G039082F02LogY ^ 2))))) + ((q11EdgeS003G039082F02LogUp - q11EdgeS003G039082F02LogDown) / q11EdgeS003G039082F02LogDown)) + ((q11EdgeS003G039082F02LogK : Rat) * L2.hi)) = N3.frac (5271994543974655698147300591608533115047391722917778656792661260317582039221768299130516830118607877729510911481006228621415637257901656506762138511597805097612611646265301) (1682933251270149437824536834352388160721281361747456900261766397049461738396049578027178290571101297220232411359322713577268604403373846823518138689126400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1682933251270149437824536834352388160721281361747456900261766397049461738396049578027178290571101297220232411359322713577268604403373846823518138689126400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3444354847574 : Int) * 1682933251270149437824536834352388160721281361747456900261766397049461738396049578027178290571101297220232411359322713577268604403373846823518138689126400000000000000000000 ≤ (5271994543506338342196856182926393430451673101763254422052990877617381086903024273049383005598029120765407917143549739008278986159482119231740109187900099979972987261413419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1032312387932291276200449584880460382721699391463192369071534078989925548217495068212828913916464874747658528503727821508728266499839355165858729033890624305980759179526144 rfl
  have hInt115 : (5271994543506338342196856182926393430451673101763254422052990877617381086903024273049383005598029120765407917143549739008278986159482119231740109187900099979972987261413419 : Int) * 1099511627776 < ((3444354847574 : Int)+1) * 1682933251270149437824536834352388160721281361747456900261766397049461738396049578027178290571101297220232411359322713577268604403373846823518138689126400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650620863337858161624087249471927777999581970284264531190232318059536190178554509814349376654636422472573882855594892068540337903534491657659409655235775694019240820473855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F02LogY) * q11EdgeS003G039082F02LogP6) / ((1 : Rat) - (q11EdgeS003G039082F02LogY ^ 2))))) + ((q11EdgeS003G039082F02LogK : Rat) * L2.lo))) = N3.frac (3444354847574) 1099511627776 := root129_rdn_cert (3444354847574 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1682933251270149437824536834352388160721281361747456900261766397049461738396049578027178290571101297220232411359322713577268604403373846823518138689126400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3444354847881 : Int)-1) * 1682933251270149437824536834352388160721281361747456900261766397049461738396049578027178290571101297220232411359322713577268604403373846823518138689126400000000000000000000 < (5271994543974655698147300591608533115047391722917778656792661260317582039221768299130516830118607877729510911481006228621415637257901656506762138511597805097612611646265301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 975115856092094682589369861495496828094812462197090973365835868142239311369573834210163878367047229049036194665693229213179129287621075126976455412801202651696213656600575 rfl
  have hInt119 : (5271994543974655698147300591608533115047391722917778656792661260317582039221768299130516830118607877729510911481006228621415637257901656506762138511597805097612611646265301 : Int) * 1099511627776 ≤ (3444354847881 : Int) * 1682933251270149437824536834352388160721281361747456900261766397049461738396049578027178290571101297220232411359322713577268604403373846823518138689126400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 707817395178054755235166972856891332626468899550365926895930528907222427026475743817014412204054068171196216693629484364089475115752771696541683276325197348303786343399424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F02LogY) * q11EdgeS003G039082F02LogP6) / ((1 : Rat) - (q11EdgeS003G039082F02LogY ^ 2))))) + ((q11EdgeS003G039082F02LogUp - q11EdgeS003G039082F02LogDown) / q11EdgeS003G039082F02LogDown)) + ((q11EdgeS003G039082F02LogK : Rat) * L2.hi))) = N3.frac (3444354847881) 1099511627776 := root129_rup_cert (3444354847881 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G039082F02LogPositive.lo = N3.frac (1722177423787) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G039082F02LogPositive.hi = N3.frac (3444354847881) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3444354847574 : Int) * 549755813888 = (1722177423787 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F02LogY) * q11EdgeS003G039082F02LogP6) / ((1 : Rat) - (q11EdgeS003G039082F02LogY ^ 2))))) + ((q11EdgeS003G039082F02LogK : Rat) * L2.lo))) = q11EdgeS003G039082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3444354847881 : Int) * 1099511627776 = (3444354847881 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G039082F02LogY * q11EdgeS003G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F02LogY) * q11EdgeS003G039082F02LogP6) / ((1 : Rat) - (q11EdgeS003G039082F02LogY ^ 2))))) + ((q11EdgeS003G039082F02LogUp - q11EdgeS003G039082F02LogDown) / q11EdgeS003G039082F02LogDown)) + ((q11EdgeS003G039082F02LogK : Rat) * L2.hi))) = q11EdgeS003G039082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G039082F02LogValue : QI := ⟨((1722177423787 : Rat) / 549755813888), ((3444354847881 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082F02LogValue_exact : logI q11EdgeS003G039082F02LogArgument = q11EdgeS003G039082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082F02LogArgument q11EdgeS003G039082F02LogK q11EdgeS003G039082F02LogPositive q11EdgeS003G039082F02LogValue q11EdgeS003G039082F02LogK_exact q11EdgeS003G039082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F02LogArgument = N3.frac (645582055302371700376232876470133153746427081) (28149506860782284146139968527831702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt7 : (0 : Int) * 28149506860782284146139968527831702025000000 < (645582055302371700376232876470133153746427081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645582055302371700376232876470133153746427080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082F02LogPositive.lo = N3.frac (1722177423787) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G039082F02LogPositive.hi = N3.frac (3444354847881) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G039082F02LogValue.lo = N3.frac (1722177423787) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G039082F02LogValue.hi = N3.frac (3444354847881) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1722177423787 : Int) * 549755813888 = (1722177423787 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G039082F02LogPositive.lo = q11EdgeS003G039082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3444354847881 : Int) * 1099511627776 = (3444354847881 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G039082F02LogPositive.hi = q11EdgeS003G039082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082F02AtanMagnitude : Rat := ((25250124457075147979741 : Rat) / 2830772015650000000000)
def q11EdgeS003G039082F02AtanReduced : Rat := ((2830772015650000000000 : Rat) / 25250124457075147979741)
def q11EdgeS003G039082F02AtanRatio : Rat := ((2830772015650000000000 : Rat) / 25250124457075147979741)
def q11EdgeS003G039082F02AtanDown : Rat := ((123265402199 : Rat) / 1099511627776)
def q11EdgeS003G039082F02AtanUp : Rat := ((15408175275 : Rat) / 137438953472)
def q11EdgeS003G039082F02AtanIndex : Nat := 0
theorem q11EdgeS003G039082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082F02AtanArgument = q11EdgeS003G039082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082F02AtanArgument = N3.frac (25250124457075147979741) (2830772015650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (0 : Int) * 2830772015650000000000 ≤ (25250124457075147979741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25250124457075147979741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082F02AtanMagnitude = N3.frac (25250124457075147979741) (2830772015650000000000) := rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25250124457075147979741 : Int) * 2830772015650000000000 = (25250124457075147979741 : Int) * 2830772015650000000000 := rfl
  have hBridge11 : q11EdgeS003G039082F02AtanArgument = q11EdgeS003G039082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082F02AtanMagnitude = q11EdgeS003G039082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G039082F02AtanMagnitude = N3.frac (25250124457075147979741) (2830772015650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (1 : Int) * 2830772015650000000000 < (25250124457075147979741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22419352441425147979740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25250124457075147979741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25250124457075147979741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2830772015650000000000 * (25250124457075147979741 : Int) = (2830772015650000000000 : Int) * 1 * (25250124457075147979741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082F02AtanMagnitude) = N3.frac (2830772015650000000000) (25250124457075147979741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082F02AtanReduced = N3.frac (2830772015650000000000) (25250124457075147979741) := rfl
  have hInt14 : (25250124457075147979741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25250124457075147979741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2830772015650000000000 : Int) * 25250124457075147979741 = (2830772015650000000000 : Int) * 25250124457075147979741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082F02AtanMagnitude) = q11EdgeS003G039082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082F02AtanIndex_exact : atIdx q11EdgeS003G039082F02AtanReduced = q11EdgeS003G039082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G039082F02AtanReduced = N3.frac (2830772015650000000000) (25250124457075147979741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (25250124457075147979741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25250124457075147979740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2830772015650000000000 : Int) * 8 < (1 : Int) * 25250124457075147979741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2603948331875147979740 rfl
  have hBridge13 : q11EdgeS003G039082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G039082F02AtanIndex]
theorem q11EdgeS003G039082F02AtanRatio_exact : (q11EdgeS003G039082F02AtanReduced - (q11EdgeS003G039082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082F02AtanReduced * ((q11EdgeS003G039082F02AtanIndex : Rat) / 4)) = q11EdgeS003G039082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G039082F02AtanReduced = N3.frac (2830772015650000000000) (25250124457075147979741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G039082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G039082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G039082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (25250124457075147979741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25250124457075147979741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2830772015650000000000 : Int) * 1 - (0 : Int) * 25250124457075147979741) * (25250124457075147979741 : Int) = (2830772015650000000000 : Int) * 25250124457075147979741 * 1 := rfl
  have hBridge16 : (q11EdgeS003G039082F02AtanReduced - ((q11EdgeS003G039082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2830772015650000000000) (25250124457075147979741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (25250124457075147979741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2830772015650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 25250124457075147979741 * 1 := rfl
  have hBridge22 : (q11EdgeS003G039082F02AtanReduced * ((q11EdgeS003G039082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082F02AtanReduced * ((q11EdgeS003G039082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (25250124457075147979741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25250124457075147979741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2830772015650000000000 : Int) * 1 * (25250124457075147979741 : Int) = (2830772015650000000000 : Int) * 25250124457075147979741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082F02AtanReduced - ((q11EdgeS003G039082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082F02AtanReduced * ((q11EdgeS003G039082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2830772015650000000000) (25250124457075147979741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082F02AtanRatio = N3.frac (2830772015650000000000) (25250124457075147979741) := rfl
  have hInt35 : (25250124457075147979741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (25250124457075147979741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2830772015650000000000 : Int) * 25250124457075147979741 = (2830772015650000000000 : Int) * 25250124457075147979741 := rfl
  have hBridge38 : ((q11EdgeS003G039082F02AtanReduced - ((q11EdgeS003G039082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082F02AtanReduced * ((q11EdgeS003G039082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082F02AtanDown_exact : rdn q11EdgeS003G039082F02AtanRatio = q11EdgeS003G039082F02AtanDown := by
  have hBridge1 : q11EdgeS003G039082F02AtanRatio = N3.frac (2830772015650000000000) (25250124457075147979741) := rfl
  have hInt2 : 0 < (25250124457075147979741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (123265402199 : Int) * 25250124457075147979741 ≤ (2830772015650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13905419804183331149541 rfl
  have hInt4 : (2830772015650000000000 : Int) * 1099511627776 < ((123265402199 : Int)+1) * 25250124457075147979741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11344704652891816830199 rfl
  have hBridge5 : (rdn q11EdgeS003G039082F02AtanRatio) = N3.frac (123265402199) 1099511627776 := root129_rdn_cert (123265402199 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123265402199 : Int) * 1099511627776 = (123265402199 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082F02AtanRatio) = q11EdgeS003G039082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082F02AtanUp_exact : rup q11EdgeS003G039082F02AtanRatio = q11EdgeS003G039082F02AtanUp := by
  have hBridge1 : q11EdgeS003G039082F02AtanRatio = N3.frac (2830772015650000000000) (25250124457075147979741) := rfl
  have hInt2 : 0 < (25250124457075147979741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((123265402200 : Int)-1) * 25250124457075147979741 < (2830772015650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13905419804183331149540 rfl
  have hInt4 : (2830772015650000000000 : Int) * 1099511627776 ≤ (123265402200 : Int) * 25250124457075147979741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11344704652891816830200 rfl
  have hBridge5 : (rup q11EdgeS003G039082F02AtanRatio) = N3.frac (123265402200) 1099511627776 := root129_rup_cert (123265402200 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082F02AtanUp = N3.frac (15408175275) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123265402200 : Int) * 137438953472 = (15408175275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082F02AtanRatio) = q11EdgeS003G039082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082F02AtanH0 : Rat := ((8910290522969251288320272722375527898475419138199941275228121523727763058979527654111226991060406508741959896228447441143253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G039082F02AtanH1 : Rat := ((2448626077162521604204116741459664660079447927977029304411849342916201205928784810624578491850427387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G039082F02AtanH2 : Rat := ((1213539107892404712185602888606240743924545777209432979900181563907466807093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G039082F02AtanH3 : Rat := ((143288805105656041111343195121881636852540863893535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G039082F02AtanH4 : Rat := ((13161434781347389815447527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G039082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082F02AtanP1 : Rat := ((15194359379281234035601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G039082F02AtanP2 : Rat := ((230868556946751607654135241086338424535431201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G039082F02AtanP3 : Rat := ((3507899823624998989306452226022939444094556805124115889267920186801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G039082F02AtanP4 : Rat := ((53300290586675489995916107672319277615159516405049041258923540961369230396221019004302401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G039082F02AtanP5 : Rat := ((809863770194067999669265322237823864484130139633221636821434377655834263530499422171916221381089458015003778001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G039082F02AtanP6 : Rat := ((12305361172588299017317189049481737323734214677485718052612619739260116144389747720027027879188403554974578087013485588673482734613601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G039082F02AtanH6_exact : hsum (-q11EdgeS003G039082F02AtanDown ^ 2) 6 0 = q11EdgeS003G039082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123265402199 : Int) * (123265402199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15194359379281234035601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02AtanDown ^ 2) = (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) := pow_two q11EdgeS003G039082F02AtanDown
  have hBridge8 : (q11EdgeS003G039082F02AtanDown ^ 2) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F02AtanDown ^ 2)) = N3.frac (-15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082F02AtanH5_exact : hsum (-q11EdgeS003G039082F02AtanDown ^ 2) 5 1 = q11EdgeS003G039082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123265402199 : Int) * (123265402199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15194359379281234035601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02AtanDown ^ 2) = (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) := pow_two q11EdgeS003G039082F02AtanDown
  have hBridge8 : (q11EdgeS003G039082F02AtanDown ^ 2) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F02AtanDown ^ 2)) = N3.frac (-15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15194359379281234035601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH6)) = q11EdgeS003G039082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F02AtanDown ^ 2) 5 0 q11EdgeS003G039082F02AtanH6 q11EdgeS003G039082F02AtanH5 q11EdgeS003G039082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4688fe9a701747a3 : q11EdgeS003G039082F02AtanH4 = N3.frac (13161434781347389815447527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F02AtanH4_exact : hsum (-q11EdgeS003G039082F02AtanDown ^ 2) 4 2 = q11EdgeS003G039082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123265402199 : Int) * (123265402199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15194359379281234035601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02AtanDown ^ 2) = (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) := pow_two q11EdgeS003G039082F02AtanDown
  have hBridge8 : (q11EdgeS003G039082F02AtanDown ^ 2) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F02AtanDown ^ 2)) = N3.frac (-15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F02AtanH4 = N3.frac (13161434781347389815447527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4688fe9a701747a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15194359379281234035601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15194359379281234035601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH5) = N3.frac (-15194359379281234035601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15194359379281234035601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13161434781347389815447527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH5)) = N3.frac (13161434781347389815447527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13161434781347389815447527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13161434781347389815447527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH5)) = q11EdgeS003G039082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F02AtanDown ^ 2) 4 1 q11EdgeS003G039082F02AtanH5 q11EdgeS003G039082F02AtanH4 q11EdgeS003G039082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_77e01ecc1ee9686f : q11EdgeS003G039082F02AtanH3 = N3.frac (143288805105656041111343195121881636852540863893535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F02AtanH3_exact : hsum (-q11EdgeS003G039082F02AtanDown ^ 2) 3 3 = q11EdgeS003G039082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123265402199 : Int) * (123265402199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15194359379281234035601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02AtanDown ^ 2) = (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) := pow_two q11EdgeS003G039082F02AtanDown
  have hBridge8 : (q11EdgeS003G039082F02AtanDown ^ 2) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F02AtanDown ^ 2)) = N3.frac (-15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F02AtanH3 = N3.frac (143288805105656041111343195121881636852540863893535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77e01ecc1ee9686f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F02AtanH4 = N3.frac (13161434781347389815447527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4688fe9a701747a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15194359379281234035601 : Int) * (13161434781347389815447527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-199979570014763970117371902432911727628065408727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH4) = N3.frac (-199979570014763970117371902432911727628065408727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-199979570014763970117371902432911727628065408727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143288805105656041111343195121881636852540863893535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH4)) = N3.frac (143288805105656041111343195121881636852540863893535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143288805105656041111343195121881636852540863893535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143288805105656041111343195121881636852540863893535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH4)) = q11EdgeS003G039082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F02AtanDown ^ 2) 3 2 q11EdgeS003G039082F02AtanH4 q11EdgeS003G039082F02AtanH3 q11EdgeS003G039082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d085dae487870814 : q11EdgeS003G039082F02AtanH2 = N3.frac (1213539107892404712185602888606240743924545777209432979900181563907466807093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F02AtanH2_exact : hsum (-q11EdgeS003G039082F02AtanDown ^ 2) 2 4 = q11EdgeS003G039082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123265402199 : Int) * (123265402199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15194359379281234035601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02AtanDown ^ 2) = (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) := pow_two q11EdgeS003G039082F02AtanDown
  have hBridge8 : (q11EdgeS003G039082F02AtanDown ^ 2) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F02AtanDown ^ 2)) = N3.frac (-15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F02AtanH2 = N3.frac (1213539107892404712185602888606240743924545777209432979900181563907466807093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d085dae487870814
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F02AtanH3 = N3.frac (143288805105656041111343195121881636852540863893535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77e01ecc1ee9686f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15194359379281234035601 : Int) * (143288805105656041111343195121881636852540863893535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2177181599803125643124455881720357508780112665074191615618306717663739535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH3) = N3.frac (-2177181599803125643124455881720357508780112665074191615618306717663739535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2177181599803125643124455881720357508780112665074191615618306717663739535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213539107892404712185602888606240743924545777209432979900181563907466807093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH3)) = N3.frac (1213539107892404712185602888606240743924545777209432979900181563907466807093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213539107892404712185602888606240743924545777209432979900181563907466807093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213539107892404712185602888606240743924545777209432979900181563907466807093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH3)) = q11EdgeS003G039082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F02AtanDown ^ 2) 2 3 q11EdgeS003G039082F02AtanH3 q11EdgeS003G039082F02AtanH2 q11EdgeS003G039082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_08302e707d9395d6 : q11EdgeS003G039082F02AtanH1 = N3.frac (2448626077162521604204116741459664660079447927977029304411849342916201205928784810624578491850427387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F02AtanH1_exact : hsum (-q11EdgeS003G039082F02AtanDown ^ 2) 1 5 = q11EdgeS003G039082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123265402199 : Int) * (123265402199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15194359379281234035601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02AtanDown ^ 2) = (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) := pow_two q11EdgeS003G039082F02AtanDown
  have hBridge8 : (q11EdgeS003G039082F02AtanDown ^ 2) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F02AtanDown ^ 2)) = N3.frac (-15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F02AtanH1 = N3.frac (2448626077162521604204116741459664660079447927977029304411849342916201205928784810624578491850427387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08302e707d9395d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F02AtanH2 = N3.frac (1213539107892404712185602888606240743924545777209432979900181563907466807093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d085dae487870814
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15194359379281234035601 : Int) * (1213539107892404712185602888606240743924545777209432979900181563907466807093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18438949326129540962133329166168032286675795344904644876983714118462577347855024651942718561317893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH2) = N3.frac (-18438949326129540962133329166168032286675795344904644876983714118462577347855024651942718561317893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18438949326129540962133329166168032286675795344904644876983714118462577347855024651942718561317893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448626077162521604204116741459664660079447927977029304411849342916201205928784810624578491850427387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH2)) = N3.frac (2448626077162521604204116741459664660079447927977029304411849342916201205928784810624578491850427387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448626077162521604204116741459664660079447927977029304411849342916201205928784810624578491850427387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448626077162521604204116741459664660079447927977029304411849342916201205928784810624578491850427387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH2)) = q11EdgeS003G039082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F02AtanDown ^ 2) 1 4 q11EdgeS003G039082F02AtanH2 q11EdgeS003G039082F02AtanH1 q11EdgeS003G039082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7a1b7a7fc13a0302 : q11EdgeS003G039082F02AtanH0 = N3.frac (8910290522969251288320272722375527898475419138199941275228121523727763058979527654111226991060406508741959896228447441143253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F02AtanH0_exact : hsum (-q11EdgeS003G039082F02AtanDown ^ 2) 0 6 = q11EdgeS003G039082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123265402199 : Int) * (123265402199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15194359379281234035601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F02AtanDown ^ 2) = (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) := pow_two q11EdgeS003G039082F02AtanDown
  have hBridge8 : (q11EdgeS003G039082F02AtanDown ^ 2) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F02AtanDown ^ 2)) = N3.frac (-15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F02AtanH0 = N3.frac (8910290522969251288320272722375527898475419138199941275228121523727763058979527654111226991060406508741959896228447441143253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a1b7a7fc13a0302
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F02AtanH1 = N3.frac (2448626077162521604204116741459664660079447927977029304411849342916201205928784810624578491850427387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08302e707d9395d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15194359379281234035601 : Int) * (2448626077162521604204116741459664660079447927977029304411849342916201205928784810624578491850427387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-37205304601886974837487208614908246077011433953318196730113146685580951308827085280494158055271077183444594657122623404587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH1) = N3.frac (-37205304601886974837487208614908246077011433953318196730113146685580951308827085280494158055271077183444594657122623404587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-37205304601886974837487208614908246077011433953318196730113146685580951308827085280494158055271077183444594657122623404587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8910290522969251288320272722375527898475419138199941275228121523727763058979527654111226991060406508741959896228447441143253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH1)) = N3.frac (8910290522969251288320272722375527898475419138199941275228121523727763058979527654111226991060406508741959896228447441143253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8910290522969251288320272722375527898475419138199941275228121523727763058979527654111226991060406508741959896228447441143253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8910290522969251288320272722375527898475419138199941275228121523727763058979527654111226991060406508741959896228447441143253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082F02AtanDown ^ 2)) * q11EdgeS003G039082F02AtanH1)) = q11EdgeS003G039082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F02AtanDown ^ 2) 0 5 q11EdgeS003G039082F02AtanH1 q11EdgeS003G039082F02AtanH0 q11EdgeS003G039082F02AtanH1_exact hBridge33
theorem q11EdgeS003G039082F02AtanP0_exact : (q11EdgeS003G039082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G039082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0bda9fb46997d8cd : q11EdgeS003G039082F02AtanP1 = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F02AtanP1_exact : (q11EdgeS003G039082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G039082F02AtanP1 = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0bda9fb46997d8cd
  have hBridge2 : q11EdgeS003G039082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123265402199 : Int) * (123265402199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15194359379281234035601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F02AtanDown ^ 2) = (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) := pow_two q11EdgeS003G039082F02AtanDown
  have hBridge10 : (q11EdgeS003G039082F02AtanDown ^ 2) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15194359379281234035601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15194359379281234035601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F02AtanP0 * (q11EdgeS003G039082F02AtanDown ^ 2)) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15194359379281234035601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15194359379281234035601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F02AtanP0 * (q11EdgeS003G039082F02AtanDown ^ 2)) = q11EdgeS003G039082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F02AtanDown ^ 2) 0 q11EdgeS003G039082F02AtanP0 q11EdgeS003G039082F02AtanP1 q11EdgeS003G039082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_67fb2390d7328eba : q11EdgeS003G039082F02AtanP2 = N3.frac (230868556946751607654135241086338424535431201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F02AtanP2_exact : (q11EdgeS003G039082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G039082F02AtanP2 = N3.frac (230868556946751607654135241086338424535431201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67fb2390d7328eba
  have hBridge2 : q11EdgeS003G039082F02AtanP1 = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0bda9fb46997d8cd
  have hBridge3 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123265402199 : Int) * (123265402199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15194359379281234035601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F02AtanDown ^ 2) = (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) := pow_two q11EdgeS003G039082F02AtanDown
  have hBridge10 : (q11EdgeS003G039082F02AtanDown ^ 2) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15194359379281234035601 : Int) * (15194359379281234035601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (230868556946751607654135241086338424535431201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F02AtanP1 * (q11EdgeS003G039082F02AtanDown ^ 2)) = N3.frac (230868556946751607654135241086338424535431201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (230868556946751607654135241086338424535431201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (230868556946751607654135241086338424535431201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F02AtanP1 * (q11EdgeS003G039082F02AtanDown ^ 2)) = q11EdgeS003G039082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F02AtanDown ^ 2) 1 q11EdgeS003G039082F02AtanP1 q11EdgeS003G039082F02AtanP2 q11EdgeS003G039082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a0ffa128267af24c : q11EdgeS003G039082F02AtanP3 = N3.frac (3507899823624998989306452226022939444094556805124115889267920186801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F02AtanP3_exact : (q11EdgeS003G039082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G039082F02AtanP3 = N3.frac (3507899823624998989306452226022939444094556805124115889267920186801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a0ffa128267af24c
  have hBridge2 : q11EdgeS003G039082F02AtanP2 = N3.frac (230868556946751607654135241086338424535431201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67fb2390d7328eba
  have hBridge3 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123265402199 : Int) * (123265402199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15194359379281234035601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F02AtanDown ^ 2) = (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) := pow_two q11EdgeS003G039082F02AtanDown
  have hBridge10 : (q11EdgeS003G039082F02AtanDown ^ 2) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (230868556946751607654135241086338424535431201 : Int) * (15194359379281234035601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3507899823624998989306452226022939444094556805124115889267920186801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F02AtanP2 * (q11EdgeS003G039082F02AtanDown ^ 2)) = N3.frac (3507899823624998989306452226022939444094556805124115889267920186801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3507899823624998989306452226022939444094556805124115889267920186801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3507899823624998989306452226022939444094556805124115889267920186801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F02AtanP2 * (q11EdgeS003G039082F02AtanDown ^ 2)) = q11EdgeS003G039082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F02AtanDown ^ 2) 2 q11EdgeS003G039082F02AtanP2 q11EdgeS003G039082F02AtanP3 q11EdgeS003G039082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ee00590cb9bef866 : q11EdgeS003G039082F02AtanP4 = N3.frac (53300290586675489995916107672319277615159516405049041258923540961369230396221019004302401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F02AtanP4_exact : (q11EdgeS003G039082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G039082F02AtanP4 = N3.frac (53300290586675489995916107672319277615159516405049041258923540961369230396221019004302401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee00590cb9bef866
  have hBridge2 : q11EdgeS003G039082F02AtanP3 = N3.frac (3507899823624998989306452226022939444094556805124115889267920186801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a0ffa128267af24c
  have hBridge3 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123265402199 : Int) * (123265402199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15194359379281234035601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F02AtanDown ^ 2) = (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) := pow_two q11EdgeS003G039082F02AtanDown
  have hBridge10 : (q11EdgeS003G039082F02AtanDown ^ 2) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3507899823624998989306452226022939444094556805124115889267920186801 : Int) * (15194359379281234035601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (53300290586675489995916107672319277615159516405049041258923540961369230396221019004302401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F02AtanP3 * (q11EdgeS003G039082F02AtanDown ^ 2)) = N3.frac (53300290586675489995916107672319277615159516405049041258923540961369230396221019004302401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53300290586675489995916107672319277615159516405049041258923540961369230396221019004302401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (53300290586675489995916107672319277615159516405049041258923540961369230396221019004302401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F02AtanP3 * (q11EdgeS003G039082F02AtanDown ^ 2)) = q11EdgeS003G039082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F02AtanDown ^ 2) 3 q11EdgeS003G039082F02AtanP3 q11EdgeS003G039082F02AtanP4 q11EdgeS003G039082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1a186d7d15f8d05b : q11EdgeS003G039082F02AtanP5 = N3.frac (809863770194067999669265322237823864484130139633221636821434377655834263530499422171916221381089458015003778001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F02AtanP5_exact : (q11EdgeS003G039082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G039082F02AtanP5 = N3.frac (809863770194067999669265322237823864484130139633221636821434377655834263530499422171916221381089458015003778001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a186d7d15f8d05b
  have hBridge2 : q11EdgeS003G039082F02AtanP4 = N3.frac (53300290586675489995916107672319277615159516405049041258923540961369230396221019004302401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee00590cb9bef866
  have hBridge3 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123265402199 : Int) * (123265402199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15194359379281234035601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F02AtanDown ^ 2) = (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) := pow_two q11EdgeS003G039082F02AtanDown
  have hBridge10 : (q11EdgeS003G039082F02AtanDown ^ 2) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53300290586675489995916107672319277615159516405049041258923540961369230396221019004302401 : Int) * (15194359379281234035601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (809863770194067999669265322237823864484130139633221636821434377655834263530499422171916221381089458015003778001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F02AtanP4 * (q11EdgeS003G039082F02AtanDown ^ 2)) = N3.frac (809863770194067999669265322237823864484130139633221636821434377655834263530499422171916221381089458015003778001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (809863770194067999669265322237823864484130139633221636821434377655834263530499422171916221381089458015003778001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (809863770194067999669265322237823864484130139633221636821434377655834263530499422171916221381089458015003778001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F02AtanP4 * (q11EdgeS003G039082F02AtanDown ^ 2)) = q11EdgeS003G039082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F02AtanDown ^ 2) 4 q11EdgeS003G039082F02AtanP4 q11EdgeS003G039082F02AtanP5 q11EdgeS003G039082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_556ca9e0e9e590c5 : q11EdgeS003G039082F02AtanP6 = N3.frac (12305361172588299017317189049481737323734214677485718052612619739260116144389747720027027879188403554974578087013485588673482734613601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F02AtanP6_exact : (q11EdgeS003G039082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G039082F02AtanP6 = N3.frac (12305361172588299017317189049481737323734214677485718052612619739260116144389747720027027879188403554974578087013485588673482734613601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_556ca9e0e9e590c5
  have hBridge2 : q11EdgeS003G039082F02AtanP5 = N3.frac (809863770194067999669265322237823864484130139633221636821434377655834263530499422171916221381089458015003778001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a186d7d15f8d05b
  have hBridge3 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123265402199 : Int) * (123265402199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15194359379281234035601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F02AtanDown ^ 2) = (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanDown) := pow_two q11EdgeS003G039082F02AtanDown
  have hBridge10 : (q11EdgeS003G039082F02AtanDown ^ 2) = N3.frac (15194359379281234035601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (809863770194067999669265322237823864484130139633221636821434377655834263530499422171916221381089458015003778001 : Int) * (15194359379281234035601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12305361172588299017317189049481737323734214677485718052612619739260116144389747720027027879188403554974578087013485588673482734613601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F02AtanP5 * (q11EdgeS003G039082F02AtanDown ^ 2)) = N3.frac (12305361172588299017317189049481737323734214677485718052612619739260116144389747720027027879188403554974578087013485588673482734613601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12305361172588299017317189049481737323734214677485718052612619739260116144389747720027027879188403554974578087013485588673482734613601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12305361172588299017317189049481737323734214677485718052612619739260116144389747720027027879188403554974578087013485588673482734613601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F02AtanP5 * (q11EdgeS003G039082F02AtanDown ^ 2)) = q11EdgeS003G039082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F02AtanDown ^ 2) 5 q11EdgeS003G039082F02AtanP5 q11EdgeS003G039082F02AtanP6 q11EdgeS003G039082F02AtanP5_exact hBridge19
def q11EdgeS003G039082F02AtanSeries : QI := ⟨((17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401 : Rat) / (45045 * 2 ^ 520)), ((17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G039082F02AtanShifted : QI := ⟨((17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401 : Rat) / (45045 * 2 ^ 520)), ((17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G039082F02AtanPositive : QI := ⟨((4303039480512964762561749583478133497610610663318496325402512038235721439850865548766510953987436099620556760715220512215130496015966903838529805327047231283657024992571780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4303039480515847353113325382795384011270645339681192906215973835433850438040658874061621402368685110950478300843508286267107630033554259474904941894633299286745661252812968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G039082F02AtanValue : QI := ⟨((1604355983797 : Rat) / 1099511627776), ((1604355983799 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d019c064496094e8 : q11EdgeS003G039082F02AtanSeries.lo = N3.frac (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72625b6499f5ba3d : q11EdgeS003G039082F02AtanSeries.hi = N3.frac (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F02AtanSeries_exact : atser q11EdgeS003G039082F02AtanRatio = q11EdgeS003G039082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082F02AtanRatio q11EdgeS003G039082F02AtanDown q11EdgeS003G039082F02AtanUp q11EdgeS003G039082F02AtanH0 q11EdgeS003G039082F02AtanP6 q11EdgeS003G039082F02AtanSeries
    q11EdgeS003G039082F02AtanDown_exact q11EdgeS003G039082F02AtanUp_exact q11EdgeS003G039082F02AtanH0_exact q11EdgeS003G039082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F02AtanDown = N3.frac (123265402199) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082F02AtanUp = N3.frac (15408175275) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G039082F02AtanH0 = N3.frac (8910290522969251288320272722375527898475419138199941275228121523727763058979527654111226991060406508741959896228447441143253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a1b7a7fc13a0302
  have hBridge7 : q11EdgeS003G039082F02AtanP6 = N3.frac (12305361172588299017317189049481737323734214677485718052612619739260116144389747720027027879188403554974578087013485588673482734613601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_556ca9e0e9e590c5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (123265402199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123265402199 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G039082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (123265402199 : Int) * (8910290522969251288320272722375527898475419138199941275228121523727763058979527654111226991060406508741959896228447441143253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1098330545023742807764697328248988113120517778985317726169175355097551435247686034791063350934445585804515096116127877017855461420213347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanH0) = N3.frac (1098330545023742807764697328248988113120517778985317726169175355097551435247686034791063350934445585804515096116127877017855461420213347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (123265402199 : Int) * (12305361172588299017317189049481737323734214677485718052612619739260116144389747720027027879188403554974578087013485588673482734613601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1516825294143054932210879774140484863715367840797686105833609614902944727217655410121274838678744545900662775116049319824727128168227906120708599 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanP6) = N3.frac (1516825294143054932210879774140484863715367840797686105833609614902944727217655410121274838678744545900662775116049319824727128168227906120708599) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1516825294143054932210879774140484863715367840797686105833609614902944727217655410121274838678744545900662775116049319824727128168227906120708599 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1516825294143054932210879774140484863715367840797686105833609614902944727217655410121274838678744545900662775116049319824727128168227906120708599 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanP6) / (13 : Rat)) = N3.frac (1516825294143054932210879774140484863715367840797686105833609614902944727217655410121274838678744545900662775116049319824727128168227906120708599) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1098330545023742807764697328248988113120517778985317726169175355097551435247686034791063350934445585804515096116127877017855461420213347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1516825294143054932210879774140484863715367840797686105833609614902944727217655410121274838678744545900662775116049319824727128168227906120708599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanH0) - ((q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanP6) / (13 : Rat))) = N3.frac (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1098330545023742807764697328248988113120517778985317726169175355097551435247686034791063350934445585804515096116127877017855461420213347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1516825294143054932210879774140484863715367840797686105833609614902944727217655410121274838678744545900662775116049319824727128168227906120708599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17261402006563194181586915087004930956989151901779612475037825633987219099764392647712430055378761826526195102948200468306007587448789354702007449720165716199471 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanH0) + ((q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanP6) / (13 : Rat))) = N3.frac (17261402006563194181586915087004930956989151901779612475037825633987219099764392647712430055378761826526195102948200468306007587448789354702007449720165716199471) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15408175275 : Int) * 1099511627776 - (123265402199 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G039082F02AtanUp - q11EdgeS003G039082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17261402006563194181586915087004930956989151901779612475037825633987219099764392647712430055378761826526195102948200468306007587448789354702007449720165716199471 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanH0) + ((q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G039082F02AtanUp - q11EdgeS003G039082F02AtanDown)) = N3.frac (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G039082F02AtanSeries.lo = N3.frac (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d019c064496094e8
  have hBridge52 : q11EdgeS003G039082F02AtanSeries.hi = N3.frac (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72625b6499f5ba3d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanH0) - ((q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanP6) / (13 : Rat))) = q11EdgeS003G039082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanH0) + ((q11EdgeS003G039082F02AtanDown * q11EdgeS003G039082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G039082F02AtanUp - q11EdgeS003G039082F02AtanDown)) = q11EdgeS003G039082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_001a8d4bcd3d4173 : q11EdgeS003G039082F02AtanShifted.lo = N3.frac (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8664281aa4799a51 : q11EdgeS003G039082F02AtanShifted.hi = N3.frac (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F02AtanShifted_exact : atanS q11EdgeS003G039082F02AtanReduced = q11EdgeS003G039082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082F02AtanReduced q11EdgeS003G039082F02AtanRatio q11EdgeS003G039082F02AtanIndex q11EdgeS003G039082F02AtanSeries q11EdgeS003G039082F02AtanShifted
    q11EdgeS003G039082F02AtanIndex_exact q11EdgeS003G039082F02AtanRatio_exact q11EdgeS003G039082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F02AtanSeries.lo = N3.frac (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d019c064496094e8
  have hBridge5 : q11EdgeS003G039082F02AtanSeries.hi = N3.frac (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72625b6499f5ba3d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G039082F02AtanSeries.lo) = N3.frac (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G039082F02AtanSeries.hi) = N3.frac (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G039082F02AtanShifted.lo = N3.frac (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_001a8d4bcd3d4173
  have hBridge17 : q11EdgeS003G039082F02AtanShifted.hi = N3.frac (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8664281aa4799a51
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G039082F02AtanSeries.lo) = q11EdgeS003G039082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G039082F02AtanSeries.hi) = q11EdgeS003G039082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G039082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_39aafeca88d39bc8 : q11EdgeS003G039082F02AtanPositive.lo = N3.frac (4303039480512964762561749583478133497610610663318496325402512038235721439850865548766510953987436099620556760715220512215130496015966903838529805327047231283657024992571780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c367b229a16c689 : q11EdgeS003G039082F02AtanPositive.hi = N3.frac (4303039480515847353113325382795384011270645339681192906215973835433850438040658874061621402368685110950478300843508286267107630033554259474904941894633299286745661252812968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F02AtanPositive_exact : atanP q11EdgeS003G039082F02AtanMagnitude = q11EdgeS003G039082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082F02AtanMagnitude q11EdgeS003G039082F02AtanReduced q11EdgeS003G039082F02AtanShifted q11EdgeS003G039082F02AtanPositive
    q11EdgeS003G039082F02AtanReduced_exact q11EdgeS003G039082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F02AtanMagnitude = N3.frac (25250124457075147979741) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (1 : Int) * 2830772015650000000000 < (25250124457075147979741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22419352441425147979740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082F02AtanShifted.lo = N3.frac (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_001a8d4bcd3d4173
  have hBridge24 : q11EdgeS003G039082F02AtanShifted.hi = N3.frac (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8664281aa4799a51
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17261402006703813345035898957067515004205185078022058078374169259477669825010717517687566397737081014938690098789094872418371348777114808766480990531787557177391 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4303039480512964762561749583478133497610610663318496325402512038235721439850865548766510953987436099620556760715220512215130496015966903838529805327047231283657024992571780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082F02AtanShifted.hi) = N3.frac (4303039480512964762561749583478133497610610663318496325402512038235721439850865548766510953987436099620556760715220512215130496015966903838529805327047231283657024992571780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17261402006552682582298503716324709560154358341674064975901097669273792185133115240752811703386621391894151403245108875274453365662403995703801630330749205608401 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4303039480515847353113325382795384011270645339681192906215973835433850438040658874061621402368685110950478300843508286267107630033554259474904941894633299286745661252812968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082F02AtanShifted.lo) = N3.frac (4303039480515847353113325382795384011270645339681192906215973835433850438040658874061621402368685110950478300843508286267107630033554259474904941894633299286745661252812968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082F02AtanPositive.lo = N3.frac (4303039480512964762561749583478133497610610663318496325402512038235721439850865548766510953987436099620556760715220512215130496015966903838529805327047231283657024992571780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39aafeca88d39bc8
  have hBridge46 : q11EdgeS003G039082F02AtanPositive.hi = N3.frac (4303039480515847353113325382795384011270645339681192906215973835433850438040658874061621402368685110950478300843508286267107630033554259474904941894633299286745661252812968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c367b229a16c689
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4303039480512964762561749583478133497610610663318496325402512038235721439850865548766510953987436099620556760715220512215130496015966903838529805327047231283657024992571780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4303039480512964762561749583478133497610610663318496325402512038235721439850865548766510953987436099620556760715220512215130496015966903838529805327047231283657024992571780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082F02AtanShifted.hi) = q11EdgeS003G039082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4303039480515847353113325382795384011270645339681192906215973835433850438040658874061621402368685110950478300843508286267107630033554259474904941894633299286745661252812968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4303039480515847353113325382795384011270645339681192906215973835433850438040658874061621402368685110950478300843508286267107630033554259474904941894633299286745661252812968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082F02AtanShifted.lo) = q11EdgeS003G039082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082F02AtanValue_exact : atanI q11EdgeS003G039082F02AtanArgument = q11EdgeS003G039082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082F02AtanArgument q11EdgeS003G039082F02AtanMagnitude q11EdgeS003G039082F02AtanPositive q11EdgeS003G039082F02AtanValue
    q11EdgeS003G039082F02AtanMagnitude_exact q11EdgeS003G039082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F02AtanArgument = N3.frac (25250124457075147979741) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (0 : Int) * 2830772015650000000000 ≤ (25250124457075147979741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25250124457075147979741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082F02AtanPositive.lo = N3.frac (4303039480512964762561749583478133497610610663318496325402512038235721439850865548766510953987436099620556760715220512215130496015966903838529805327047231283657024992571780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39aafeca88d39bc8
  have hBridge10 : q11EdgeS003G039082F02AtanPositive.hi = N3.frac (4303039480515847353113325382795384011270645339681192906215973835433850438040658874061621402368685110950478300843508286267107630033554259474904941894633299286745661252812968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c367b229a16c689
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1604355983797 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4303039480512964762561749583478133497610610663318496325402512038235721439850865548766510953987436099620556760715220512215130496015966903838529805327047231283657024992571780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 261440807234678942210406372609739772258730884337200660129991581239055948033868778343824466980242500672990295626798780996560297948304884735698005128274130880112748749737951232 rfl
  have hInt13 : (4303039480512964762561749583478133497610610663318496325402512038235721439850865548766510953987436099620556760715220512215130496015966903838529805327047231283657024992571780557 : Int) * 1099511627776 < ((1604355983797 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2687556791418955268484476225262244303973241934942996408715505612278750989147102528150513559196164554504243518103720086975643528473883265866045665376994707519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G039082F02AtanPositive.lo) = N3.frac (1604355983797) 1099511627776 := root129_rdn_cert (1604355983797 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1604355983799 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4303039480515847353113325382795384011270645339681192906215973835433850438040658874061621402368685110950478300843508286267107630033554259474904941894633299286745661252812968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 481885038155869520673945485854606180180626600055914442189705169009065495099662145221811124156534606314350793545353767833132479552351497734813403678421542585878453218101428223 rfl
  have hInt17 : (4303039480515847353113325382795384011270645339681192906215973835433850438040658874061621402368685110950478300843508286267107630033554259474904941894633299286745661252812968499 : Int) * 1099511627776 ≤ (1604355983799 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2467112560497764690020937112017377896051346219224282626655792024508741442081309161272526902019872448862883020185165100139071346869836652866930266826847295814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G039082F02AtanPositive.hi) = N3.frac (1604355983799) 1099511627776 := root129_rup_cert (1604355983799 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082F02AtanValue.lo = N3.frac (1604355983797) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G039082F02AtanValue.hi = N3.frac (1604355983799) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1604355983797 : Int) * 1099511627776 = (1604355983797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082F02AtanPositive.lo) = q11EdgeS003G039082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1604355983799 : Int) * 1099511627776 = (1604355983799 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082F02AtanPositive.hi) = q11EdgeS003G039082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082F02 : EV := ⟨⟨((477418041639 : Rat) / 137438953472), ((954836083461 : Rat) / 274877906944)⟩, ⟨((1722177423787 : Rat) / 1099511627776), ((3444354847881 : Rat) / 2199023255552)⟩, ⟨((1604355983797 : Rat) / 1099511627776), ((1604355983799 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G039082F02AtU_exact : edge q11EdgeS003G039082F02U q11EdgeS003G039082Y = q11EdgeS003G039082F02 := by
  refine q11Edge082_exact q11EdgeS003G039082F02U q11EdgeS003G039082Y q11EdgeS003G039082F02LogArgument q11EdgeS003G039082F02AtanArgument q11EdgeS003G039082F02LogValue q11EdgeS003G039082F02AtanValue q11EdgeS003G039082F02
    q11EdgeS003G039082F02LogArgument_exact q11EdgeS003G039082F02AtanArgument_exact q11EdgeS003G039082F02LogValue_exact q11EdgeS003G039082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F02U = N3.frac (25250124457075147979741) (5305610884788130045000) := rfl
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
  have hInt18 : (0 : Int) * 5305610884788130045000 ≤ (25250124457075147979741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25250124457075147979741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082F02LogValue.lo = N3.frac (1722177423787) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G039082F02LogValue.hi = N3.frac (3444354847881) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1722177423787 : Int) * (1099511627776 : Int) = (1722177423787 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F02LogValue.lo) = N3.frac (1722177423787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3444354847881 : Int) * (2199023255552 : Int) = (3444354847881 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F02LogValue.hi) = N3.frac (3444354847881) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082F02AtanValue.lo = N3.frac (1604355983797) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G039082F02AtanValue.hi = N3.frac (1604355983799) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1722177423787 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (622665796011 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F02LogValue.lo) - (1 : Rat)) = N3.frac (622665796011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (25250124457075147979741 : Int) * (622665796011 : Int) * (5833580860279460462661122129920000 : Int) = (15722388844441516217651048266613151 : Int) * 5305610884788130045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F02LogValue.lo) - (1 : Rat))) = N3.frac (15722388844441516217651048266613151) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (1604355983797 : Int) * (9114970094186656972908003328 : Int) = (7096196909489331922536015625 : Int) * 1061122176957626009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082F02AtanValue.lo) = N3.frac (7096196909489331922536015625) (9114970094186656972908003328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15722388844441516217651048266613151 : Int) * 9114970094186656972908003328 + (7096196909489331922536015625 : Int) * 5833580860279460462661122129920000) * (5833580860279460462661122129920000 : Int) = (20263954866514688648074098266613151 : Int) * 5833580860279460462661122129920000 * 9114970094186656972908003328 := rfl
  have hBridge57 : ((q11EdgeS003G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F02AtanValue.lo)) = N3.frac (20263954866514688648074098266613151) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3444354847881 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1245331592329 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F02LogValue.hi) - (1 : Rat)) = N3.frac (1245331592329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (25250124457075147979741 : Int) * (1245331592329 : Int) * (11667161720558920925322244259840000 : Int) = (31444777696634820643624166963006789 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F02LogValue.hi) - (1 : Rat))) = N3.frac (31444777696634820643624166963006789) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (1604355983799 : Int) * (9114970094186656972908003328 : Int) = (7096196909498178085084921875 : Int) * 1061122176957626009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082F02AtanValue.hi) = N3.frac (7096196909498178085084921875) (9114970094186656972908003328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31444777696634820643624166963006789 : Int) * 9114970094186656972908003328 + (7096196909498178085084921875 : Int) * 11667161720558920925322244259840000) * (11667161720558920925322244259840000 : Int) = (40527909740792488592532866963006789 : Int) * 11667161720558920925322244259840000 * 9114970094186656972908003328 := rfl
  have hBridge77 : ((q11EdgeS003G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F02AtanValue.hi)) = N3.frac (40527909740792488592532866963006789) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5833580860279460462661122129920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3819344333112 : Int) * 5833580860279460462661122129920000 ≤ (20263954866514688648074098266613151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1978940544166114438318268587442176 rfl
  have hInt80 : (20263954866514688648074098266613151 : Int) * 1099511627776 < ((3819344333112 : Int)+1) * 5833580860279460462661122129920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3854640316113346024342853542477823 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F02AtanValue.lo))) = N3.frac (3819344333112) 1099511627776 := root129_rdn_cert (3819344333112 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11667161720558920925322244259840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3819344333844 : Int)-1) * 11667161720558920925322244259840000 < (40527909740792488592532866963006789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10893801453923600567312750963851263 rfl
  have hInt84 : (40527909740792488592532866963006789 : Int) * 1099511627776 ≤ (3819344333844 : Int) * 11667161720558920925322244259840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 773360266635320358009493295988736 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F02AtanValue.hi))) = N3.frac (3819344333844) 1099511627776 := root129_rup_cert (3819344333844 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082F02.g.lo = N3.frac (477418041639) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3819344333112 : Int) * 137438953472 = (477418041639 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F02AtanValue.lo))) = q11EdgeS003G039082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082F02.g.hi = N3.frac (954836083461) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3819344333844 : Int) * 274877906944 = (954836083461 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F02AtanValue.hi))) = q11EdgeS003G039082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082F02.l.lo = N3.frac (1722177423787) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1722177423787 : Int) * 1099511627776 = (1722177423787 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F02LogValue.lo) = q11EdgeS003G039082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082F02.l.hi = N3.frac (3444354847881) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3444354847881 : Int) * 2199023255552 = (3444354847881 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F02LogValue.hi) = q11EdgeS003G039082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082F02.a.lo = N3.frac (1604355983797) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1604355983797 : Int) * 1099511627776 = (1604355983797 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G039082F02AtanValue.lo = q11EdgeS003G039082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082F02.a.hi = N3.frac (1604355983799) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1604355983799 : Int) * 1099511627776 = (1604355983799 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G039082F02AtanValue.hi = q11EdgeS003G039082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082F02_exact : edge (q11EdgeS003G039082X + frequencyEdge 2) q11EdgeS003G039082Y = q11EdgeS003G039082F02 := by
  rw [q11EdgeS003G039082F02U_exact]
  exact q11EdgeS003G039082F02AtU_exact

end Li2Lean.P0.Q11Data
end
