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
def q11EdgeS003G039082F03U : Rat := ((30555735341863278024741 : Rat) / 5305610884788130045000)
def q11EdgeS003G039082F03LogArgument : Rat := ((941666232486579739826042241091362722608117081 : Rat) / 28149506860782284146139968527831702025000000)
def q11EdgeS003G039082F03AtanArgument : Rat := ((30555735341863278024741 : Rat) / 2830772015650000000000)
theorem q11EdgeS003G039082F03U_exact : q11EdgeS003G039082X + frequencyEdge 3 = q11EdgeS003G039082F03U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 2 + (7 : Int) * 5305610884788130045000) * (5305610884788130045000 : Int) = (30555735341863278024741 : Int) * 5305610884788130045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G039082X + frequencyEdge 3) = N3.frac (30555735341863278024741) (5305610884788130045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082F03U = N3.frac (30555735341863278024741) (5305610884788130045000) := rfl
  have hInt9 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30555735341863278024741 : Int) * 5305610884788130045000 = (30555735341863278024741 : Int) * 5305610884788130045000 := rfl
  have hBridge12 : (q11EdgeS003G039082X + frequencyEdge 3) = q11EdgeS003G039082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082F03LogArgument_exact : q11EdgeS003G039082F03U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082F03LogArgument := by
  have hBridge1 : q11EdgeS003G039082F03U = N3.frac (30555735341863278024741) (5305610884788130045000) := rfl
  have hInt2 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30555735341863278024741 : Int) * (30555735341863278024741 : Int) * (28149506860782284146139968527831702025000000 : Int) = (933652962281992575981119741091362722608117081 : Int) * 5305610884788130045000 * 5305610884788130045000 := rfl
  have hBridge6 : (q11EdgeS003G039082F03U * q11EdgeS003G039082F03U) = N3.frac (933652962281992575981119741091362722608117081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03U ^ 2) = (q11EdgeS003G039082F03U * q11EdgeS003G039082F03U) := pow_two q11EdgeS003G039082F03U
  have hBridge8 : (q11EdgeS003G039082F03U ^ 2) = N3.frac (933652962281992575981119741091362722608117081) (28149506860782284146139968527831702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((933652962281992575981119741091362722608117081 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 28149506860782284146139968527831702025000000) * (28149506860782284146139968527831702025000000 : Int) = (941666232486579739826042241091362722608117081 : Int) * 28149506860782284146139968527831702025000000 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082F03U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (941666232486579739826042241091362722608117081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082F03LogArgument = N3.frac (941666232486579739826042241091362722608117081) (28149506860782284146139968527831702025000000) := rfl
  have hInt23 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (941666232486579739826042241091362722608117081 : Int) * 28149506860782284146139968527831702025000000 = (941666232486579739826042241091362722608117081 : Int) * 28149506860782284146139968527831702025000000 := rfl
  have hBridge26 : ((q11EdgeS003G039082F03U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082F03AtanArgument_exact : q11EdgeS003G039082F03U / q11EdgeS003G039082Y = q11EdgeS003G039082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G039082F03U = N3.frac (30555735341863278024741) (5305610884788130045000) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30555735341863278024741 : Int) * 1061122176957626009 * (2830772015650000000000 : Int) = (30555735341863278024741 : Int) * 5305610884788130045000 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082F03U / q11EdgeS003G039082Y) = N3.frac (30555735341863278024741) (2830772015650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082F03AtanArgument = N3.frac (30555735341863278024741) (2830772015650000000000) := rfl
  have hInt10 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30555735341863278024741 : Int) * 2830772015650000000000 = (30555735341863278024741 : Int) * 2830772015650000000000 := rfl
  have hBridge13 : (q11EdgeS003G039082F03U / q11EdgeS003G039082Y) = q11EdgeS003G039082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082F03LogK : Int := 5
def q11EdgeS003G039082F03LogDown : Rat := ((1149412866741 : Rat) / 1099511627776)
def q11EdgeS003G039082F03LogUp : Rat := ((574706433371 : Rat) / 549755813888)
def q11EdgeS003G039082F03LogY : Rat := ((49901238965 : Rat) / 2248924494517)
theorem q11EdgeS003G039082F03LogK_exact : logRed q11EdgeS003G039082F03LogArgument = q11EdgeS003G039082F03LogK := by
  have hBridge1 : q11EdgeS003G039082F03LogArgument = N3.frac (941666232486579739826042241091362722608117081) (28149506860782284146139968527831702025000000) := rfl
  have hInt2 : (28149506860782284146139968527831702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4470196646592321796902030520149578673142679 : Int) * 941666232486579739826042241091362722608117081 + (149538436161213549587662710967382016158654922 : Int) * 28149506860782284146139968527831702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082F03LogArgument.num = (941666232486579739826042241091362722608117081 : Int) ∧ q11EdgeS003G039082F03LogArgument.den = (28149506860782284146139968527831702025000000 : Nat) := N3.canonical hInt2 (-4470196646592321796902030520149578673142679) (149538436161213549587662710967382016158654922) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 941666232486579739826042241091362722608117081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (941666232486579739826042241091362722608117081 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 941666232486579739826042241091362722608117081 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28149506860782284146139968527831702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28149506860782284146139968527831702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28149506860782284146139968527831702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (900784219545033092676478992890614464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (941666232486579739826042241091362722608117081 : Int) * 1 * (900784219545033092676478992890614464800000000 : Int) = (941666232486579739826042241091362722608117081 : Int) * 28149506860782284146139968527831702025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082F03LogArgument / pow2z (5 : Int)) = N3.frac (941666232486579739826042241091362722608117081) (900784219545033092676478992890614464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (900784219545033092676478992890614464800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900784219545033092676478992890614464799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (941666232486579739826042241091362722608117081 : Int) * 3 ≤ (4 : Int) * 900784219545033092676478992890614464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 778138180720393151227789248288369691375648757 rfl
  have hBridge42 : (q11EdgeS003G039082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (900784219545033092676478992890614464800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900784219545033092676478992890614464799999999 rfl
  have hInt45 : (2 : Int) * 900784219545033092676478992890614464800000000 ≤ (941666232486579739826042241091362722608117081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1023430258369673034125168737492859238224351243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G039082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G039082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 941666232486579739826042241091362722608117081 : Int) - (Nat.log2 28149506860782284146139968527831702025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G039082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G039082F03LogDown_exact : rdn (q11EdgeS003G039082F03LogArgument / pow2z q11EdgeS003G039082F03LogK) = q11EdgeS003G039082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G039082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G039082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F03LogArgument = N3.frac (941666232486579739826042241091362722608117081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (900784219545033092676478992890614464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (941666232486579739826042241091362722608117081 : Int) * 1 * (900784219545033092676478992890614464800000000 : Int) = (941666232486579739826042241091362722608117081 : Int) * 28149506860782284146139968527831702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F03LogArgument / pow2z q11EdgeS003G039082F03LogK) = N3.frac (941666232486579739826042241091362722608117081) (900784219545033092676478992890614464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (900784219545033092676478992890614464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1149412866741 : Int) * 900784219545033092676478992890614464800000000 ≤ (941666232486579739826042241091362722608117081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 701732009969427897633531650128532663899641856 rfl
  have hInt18 : (941666232486579739826042241091362722608117081 : Int) * 1099511627776 < ((1149412866741 : Int)+1) * 900784219545033092676478992890614464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199052209575605195042947342762081800900358143 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082F03LogArgument / pow2z q11EdgeS003G039082F03LogK)) = N3.frac (1149412866741) 1099511627776 := root129_rdn_cert (1149412866741 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082F03LogDown = N3.frac (1149412866741) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149412866741 : Int) * 1099511627776 = (1149412866741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082F03LogArgument / pow2z q11EdgeS003G039082F03LogK)) = q11EdgeS003G039082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082F03LogUp_exact : rup (q11EdgeS003G039082F03LogArgument / pow2z q11EdgeS003G039082F03LogK) = q11EdgeS003G039082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G039082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G039082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F03LogArgument = N3.frac (941666232486579739826042241091362722608117081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (900784219545033092676478992890614464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (941666232486579739826042241091362722608117081 : Int) * 1 * (900784219545033092676478992890614464800000000 : Int) = (941666232486579739826042241091362722608117081 : Int) * 28149506860782284146139968527831702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F03LogArgument / pow2z q11EdgeS003G039082F03LogK) = N3.frac (941666232486579739826042241091362722608117081) (900784219545033092676478992890614464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (900784219545033092676478992890614464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1149412866742 : Int)-1) * 900784219545033092676478992890614464800000000 < (941666232486579739826042241091362722608117081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 701732009969427897633531650128532663899641855 rfl
  have hInt18 : (941666232486579739826042241091362722608117081 : Int) * 1099511627776 ≤ (1149412866742 : Int) * 900784219545033092676478992890614464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199052209575605195042947342762081800900358144 rfl
  have hBridge19 : (rup (q11EdgeS003G039082F03LogArgument / pow2z q11EdgeS003G039082F03LogK)) = N3.frac (1149412866742) 1099511627776 := root129_rup_cert (1149412866742 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082F03LogUp = N3.frac (574706433371) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149412866742 : Int) * 549755813888 = (574706433371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082F03LogArgument / pow2z q11EdgeS003G039082F03LogK)) = q11EdgeS003G039082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082F03LogY_exact : logCoordinate q11EdgeS003G039082F03LogDown = q11EdgeS003G039082F03LogY := by
  have hBridge1 : q11EdgeS003G039082F03LogDown = N3.frac (1149412866741) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1149412866741 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (49901238965 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082F03LogDown - (1 : Rat)) = N3.frac (49901238965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1149412866741 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2248924494517 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082F03LogDown + (1 : Rat)) = N3.frac (2248924494517) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49901238965 : Int) * 1099511627776 * (2248924494517 : Int) = (49901238965 : Int) * 1099511627776 * (2248924494517 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082F03LogDown - (1 : Rat)) / (q11EdgeS003G039082F03LogDown + (1 : Rat))) = N3.frac (49901238965) (2248924494517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082F03LogDown = ((q11EdgeS003G039082F03LogDown - (1 : Rat)) / (q11EdgeS003G039082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082F03LogDown = N3.frac (49901238965) (2248924494517) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hInt23 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49901238965 : Int) * 2248924494517 = (49901238965 : Int) * 2248924494517 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082F03LogDown = q11EdgeS003G039082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082F03LogH0 : Rat := ((2293787972667020236914758357320320449572109851531130024159417313656514908244660434277645672309438526882582218754238699325167132 : Rat) / 2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157)
def q11EdgeS003G039082F03LogH1 : Rat := ((151195650546997438729963343571487738130396949651655167544065856235565333772160145633562539570949431911 : Rat) / 453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613)
def q11EdgeS003G039082F03LogH2 : Rat := ((89688187173930357466945859641424604577368956217644999146667286799369405636192 : Rat) / 448283224246298491896445710254105455740629978281015857854704158919567066761585)
def q11EdgeS003G039082F03LogH3 : Rat := ((2533384074994790646284842269794509742904090024338879 : Rat) / 17726897488167275943836311185829098189419565311782053)
def q11EdgeS003G039082F03LogH4 : Rat := ((55656686405276161902137204 : Rat) / 500708476821815852343265611)
def q11EdgeS003G039082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082F03LogP1 : Rat := ((2490133650242034271225 : Rat) / 5057661382038543963063289)
def q11EdgeS003G039082F03LogP2 : Rat := ((6200765596067717866519779030947416863000625 : Rat) / 25579938655364034550990348031499420186752619497521)
def q11EdgeS003G039082F03LogP3 : Rat := ((15440735068031329720208412975098580655938691045263881938594515625 : Rat) / 129374667892149636910951142930477765004510816242717419294286914551101606569)
def q11EdgeS003G039082F03LogP4 : Rat := ((38449493977377040449905317846687914148133825950357269100342314216085445040078750390625 : Rat) / 654333261612187171990399665440025096391362644543673797307146205230960284797746764825860762525145441)
def q11EdgeS003G039082F03LogP5 : Rat := ((95744378787845002415504849906323295793854220283086802566533337803430301388845892860251208298653605947265625 : Rat) / 3309396068239282717398298023142181282117455516126345840662035419962474937125070008929767992783883174552044356246976612815449)
def q11EdgeS003G039082F03LogP6 : Rat := ((238416299441132472442986322537830067622709825538132586981938555763745234907926887777337702259901925834116555964946011328369140625 : Rat) / 16737804692204014174981400180141887984977088214678970869324353276628163069281727343269463828415007806839042236312939790369629320979256894932863951761)
theorem q11EdgeS003G039082F03LogH6_exact : hsum (q11EdgeS003G039082F03LogY ^ 2) 6 0 = q11EdgeS003G039082F03LogH6 := by
  have hBridge1 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hInt2 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49901238965 : Int) * (49901238965 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 2248924494517 * 2248924494517 := rfl
  have hBridge6 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03LogY ^ 2) = (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) := pow_two q11EdgeS003G039082F03LogY
  have hBridge8 : (q11EdgeS003G039082F03LogY ^ 2) = N3.frac (2490133650242034271225) (5057661382038543963063289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082F03LogH5_exact : hsum (q11EdgeS003G039082F03LogY ^ 2) 5 1 = q11EdgeS003G039082F03LogH5 := by
  have hBridge1 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hInt2 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49901238965 : Int) * (49901238965 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 2248924494517 * 2248924494517 := rfl
  have hBridge6 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03LogY ^ 2) = (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) := pow_two q11EdgeS003G039082F03LogY
  have hBridge8 : (q11EdgeS003G039082F03LogY ^ 2) = N3.frac (2490133650242034271225) (5057661382038543963063289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2490133650242034271225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5057661382038543963063289 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH6)) = q11EdgeS003G039082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F03LogY ^ 2) 5 0 q11EdgeS003G039082F03LogH6 q11EdgeS003G039082F03LogH5 q11EdgeS003G039082F03LogH6_exact hBridge32
theorem q11EdgeS003G039082F03LogH4_exact : hsum (q11EdgeS003G039082F03LogY ^ 2) 4 2 = q11EdgeS003G039082F03LogH4 := by
  have hBridge1 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hInt2 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49901238965 : Int) * (49901238965 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 2248924494517 * 2248924494517 := rfl
  have hBridge6 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03LogY ^ 2) = (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) := pow_two q11EdgeS003G039082F03LogY
  have hBridge8 : (q11EdgeS003G039082F03LogY ^ 2) = N3.frac (2490133650242034271225) (5057661382038543963063289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F03LogH4 = N3.frac (55656686405276161902137204) (500708476821815852343265611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55634275202423983593696179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2490133650242034271225 : Int) * (1 : Int) * (55634275202423983593696179 : Int) = (2490133650242034271225 : Int) * 5057661382038543963063289 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH5) = N3.frac (2490133650242034271225) (55634275202423983593696179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55634275202423983593696179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (500708476821815852343265611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55634275202423983593696179 + (2490133650242034271225 : Int) * 9) * (500708476821815852343265611 : Int) = (55656686405276161902137204 : Int) * 9 * 55634275202423983593696179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH5)) = N3.frac (55656686405276161902137204) (500708476821815852343265611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (500708476821815852343265611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (500708476821815852343265611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55656686405276161902137204 : Int) * 500708476821815852343265611 = (55656686405276161902137204 : Int) * 500708476821815852343265611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH5)) = q11EdgeS003G039082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F03LogY ^ 2) 4 1 q11EdgeS003G039082F03LogH5 q11EdgeS003G039082F03LogH4 q11EdgeS003G039082F03LogH5_exact hBridge32
theorem q11EdgeS003G039082F03LogH3_exact : hsum (q11EdgeS003G039082F03LogY ^ 2) 3 3 = q11EdgeS003G039082F03LogH3 := by
  have hBridge1 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hInt2 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49901238965 : Int) * (49901238965 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 2248924494517 * 2248924494517 := rfl
  have hBridge6 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03LogY ^ 2) = (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) := pow_two q11EdgeS003G039082F03LogY
  have hBridge8 : (q11EdgeS003G039082F03LogY ^ 2) = N3.frac (2490133650242034271225) (5057661382038543963063289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F03LogH3 = N3.frac (2533384074994790646284842269794509742904090024338879) (17726897488167275943836311185829098189419565311782053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F03LogH4 = N3.frac (55656686405276161902137204) (500708476821815852343265611) := rfl
  have hInt19 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (500708476821815852343265611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2532413926881039420548044455118442598488509330254579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2490133650242034271225 : Int) * (55656686405276161902137204 : Int) * (2532413926881039420548044455118442598488509330254579 : Int) = (138592587678746533828259239438163487940099154900 : Int) * 5057661382038543963063289 * 500708476821815852343265611 := rfl
  have hBridge23 : ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH4) = N3.frac (138592587678746533828259239438163487940099154900) (2532413926881039420548044455118442598488509330254579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2532413926881039420548044455118442598488509330254579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17726897488167275943836311185829098189419565311782053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2532413926881039420548044455118442598488509330254579 + (138592587678746533828259239438163487940099154900 : Int) * 7) * (17726897488167275943836311185829098189419565311782053 : Int) = (2533384074994790646284842269794509742904090024338879 : Int) * 7 * 2532413926881039420548044455118442598488509330254579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH4)) = N3.frac (2533384074994790646284842269794509742904090024338879) (17726897488167275943836311185829098189419565311782053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17726897488167275943836311185829098189419565311782053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17726897488167275943836311185829098189419565311782053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2533384074994790646284842269794509742904090024338879 : Int) * 17726897488167275943836311185829098189419565311782053 = (2533384074994790646284842269794509742904090024338879 : Int) * 17726897488167275943836311185829098189419565311782053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH4)) = q11EdgeS003G039082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F03LogY ^ 2) 3 2 q11EdgeS003G039082F03LogH4 q11EdgeS003G039082F03LogH3 q11EdgeS003G039082F03LogH4_exact hBridge32
theorem q11EdgeS003G039082F03LogH2_exact : hsum (q11EdgeS003G039082F03LogY ^ 2) 2 4 = q11EdgeS003G039082F03LogH2 := by
  have hBridge1 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hInt2 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49901238965 : Int) * (49901238965 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 2248924494517 * 2248924494517 := rfl
  have hBridge6 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03LogY ^ 2) = (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) := pow_two q11EdgeS003G039082F03LogY
  have hBridge8 : (q11EdgeS003G039082F03LogY ^ 2) = N3.frac (2490133650242034271225) (5057661382038543963063289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F03LogH2 = N3.frac (89688187173930357466945859641424604577368956217644999146667286799369405636192) (448283224246298491896445710254105455740629978281015857854704158919567066761585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F03LogH3 = N3.frac (2533384074994790646284842269794509742904090024338879) (17726897488167275943836311185829098189419565311782053) := rfl
  have hInt19 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17726897488167275943836311185829098189419565311782053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89656644849259698379289142050821091148125995656203171570940831783913413352317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2490133650242034271225 : Int) * (2533384074994790646284842269794509742904090024338879 : Int) * (89656644849259698379289142050821091148125995656203171570940831783913413352317 : Int) = (6308464934131817531343518120702685848592112288365515145291003091198456775 : Int) * 5057661382038543963063289 * 17726897488167275943836311185829098189419565311782053 := rfl
  have hBridge23 : ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH3) = N3.frac (6308464934131817531343518120702685848592112288365515145291003091198456775) (89656644849259698379289142050821091148125995656203171570940831783913413352317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89656644849259698379289142050821091148125995656203171570940831783913413352317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (448283224246298491896445710254105455740629978281015857854704158919567066761585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89656644849259698379289142050821091148125995656203171570940831783913413352317 + (6308464934131817531343518120702685848592112288365515145291003091198456775 : Int) * 5) * (448283224246298491896445710254105455740629978281015857854704158919567066761585 : Int) = (89688187173930357466945859641424604577368956217644999146667286799369405636192 : Int) * 5 * 89656644849259698379289142050821091148125995656203171570940831783913413352317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH3)) = N3.frac (89688187173930357466945859641424604577368956217644999146667286799369405636192) (448283224246298491896445710254105455740629978281015857854704158919567066761585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (448283224246298491896445710254105455740629978281015857854704158919567066761585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (448283224246298491896445710254105455740629978281015857854704158919567066761585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89688187173930357466945859641424604577368956217644999146667286799369405636192 : Int) * 448283224246298491896445710254105455740629978281015857854704158919567066761585 = (89688187173930357466945859641424604577368956217644999146667286799369405636192 : Int) * 448283224246298491896445710254105455740629978281015857854704158919567066761585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH3)) = q11EdgeS003G039082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F03LogY ^ 2) 2 3 q11EdgeS003G039082F03LogH3 q11EdgeS003G039082F03LogH2 q11EdgeS003G039082F03LogH3_exact hBridge32
theorem q11EdgeS003G039082F03LogH1_exact : hsum (q11EdgeS003G039082F03LogY ^ 2) 1 5 = q11EdgeS003G039082F03LogH1 := by
  have hBridge1 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hInt2 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49901238965 : Int) * (49901238965 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 2248924494517 * 2248924494517 := rfl
  have hBridge6 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03LogY ^ 2) = (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) := pow_two q11EdgeS003G039082F03LogY
  have hBridge8 : (q11EdgeS003G039082F03LogY ^ 2) = N3.frac (2490133650242034271225) (5057661382038543963063289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F03LogH1 = N3.frac (151195650546997438729963343571487738130396949651655167544065856235565333772160145633562539570949431911) (453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F03LogH2 = N3.frac (89688187173930357466945859641424604577368956217644999146667286799369405636192) (448283224246298491896445710254105455740629978281015857854704158919567066761585) := rfl
  have hInt19 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (448283224246298491896445710254105455740629978281015857854704158919567066761585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2490133650242034271225 : Int) * (89688187173930357466945859641424604577368956217644999146667286799369405636192 : Int) * (453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613 : Int) = (44667114582202000181020854841940863992178762066520366115082827213507983880642958788703427640835040 : Int) * 5057661382038543963063289 * 448283224246298491896445710254105455740629978281015857854704158919567066761585 := rfl
  have hBridge23 : ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH2) = N3.frac (44667114582202000181020854841940863992178762066520366115082827213507983880642958788703427640835040) (453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613 + (44667114582202000181020854841940863992178762066520366115082827213507983880642958788703427640835040 : Int) * 3) * (453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613 : Int) = (151195650546997438729963343571487738130396949651655167544065856235565333772160145633562539570949431911 : Int) * 3 * 453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH2)) = N3.frac (151195650546997438729963343571487738130396949651655167544065856235565333772160145633562539570949431911) (453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151195650546997438729963343571487738130396949651655167544065856235565333772160145633562539570949431911 : Int) * 453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613 = (151195650546997438729963343571487738130396949651655167544065856235565333772160145633562539570949431911 : Int) * 453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH2)) = q11EdgeS003G039082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F03LogY ^ 2) 1 4 q11EdgeS003G039082F03LogH2 q11EdgeS003G039082F03LogH1 q11EdgeS003G039082F03LogH2_exact hBridge32
theorem q11EdgeS003G039082F03LogH0_exact : hsum (q11EdgeS003G039082F03LogY ^ 2) 0 6 = q11EdgeS003G039082F03LogH0 := by
  have hBridge1 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hInt2 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49901238965 : Int) * (49901238965 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 2248924494517 * 2248924494517 := rfl
  have hBridge6 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03LogY ^ 2) = (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) := pow_two q11EdgeS003G039082F03LogY
  have hBridge8 : (q11EdgeS003G039082F03LogY ^ 2) = N3.frac (2490133650242034271225) (5057661382038543963063289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F03LogH0 = N3.frac (2293787972667020236914758357320320449572109851531130024159417313656514908244660434277645672309438526882582218754238699325167132) (2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F03LogH1 = N3.frac (151195650546997438729963343571487738130396949651655167544065856235565333772160145633562539570949431911) (453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613) := rfl
  have hInt19 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2490133650242034271225 : Int) * (151195650546997438729963343571487738130396949651655167544065856235565333772160145633562539570949431911 : Int) * (2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157 : Int) = (376497377197313757737827282788821064713178855572356580626767622519776816986918089316453310207486918015479875083906644060975 : Int) * 5057661382038543963063289 * 453452950297245710189346968149937391799214312668765941533852320225055477364838508024321508429925790613 := rfl
  have hBridge23 : ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH1) = N3.frac (376497377197313757737827282788821064713178855572356580626767622519776816986918089316453310207486918015479875083906644060975) (2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157 + (376497377197313757737827282788821064713178855572356580626767622519776816986918089316453310207486918015479875083906644060975 : Int) * 1) * (2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157 : Int) = (2293787972667020236914758357320320449572109851531130024159417313656514908244660434277645672309438526882582218754238699325167132 : Int) * 1 * 2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH1)) = N3.frac (2293787972667020236914758357320320449572109851531130024159417313656514908244660434277645672309438526882582218754238699325167132) (2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2293787972667020236914758357320320449572109851531130024159417313656514908244660434277645672309438526882582218754238699325167132 : Int) * 2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157 = (2293787972667020236914758357320320449572109851531130024159417313656514908244660434277645672309438526882582218754238699325167132 : Int) * 2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082F03LogY ^ 2) * q11EdgeS003G039082F03LogH1)) = q11EdgeS003G039082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F03LogY ^ 2) 0 5 q11EdgeS003G039082F03LogH1 q11EdgeS003G039082F03LogH0 q11EdgeS003G039082F03LogH1_exact hBridge32
theorem q11EdgeS003G039082F03LogP0_exact : (q11EdgeS003G039082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082F03LogP0 := by
  have hBridge1 : q11EdgeS003G039082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082F03LogP1_exact : (q11EdgeS003G039082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082F03LogP1 := by
  have hBridge1 : q11EdgeS003G039082F03LogP1 = N3.frac (2490133650242034271225) (5057661382038543963063289) := rfl
  have hBridge2 : q11EdgeS003G039082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hInt4 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49901238965 : Int) * (49901238965 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 2248924494517 * 2248924494517 := rfl
  have hBridge8 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F03LogY ^ 2) = (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) := pow_two q11EdgeS003G039082F03LogY
  have hBridge10 : (q11EdgeS003G039082F03LogY ^ 2) = N3.frac (2490133650242034271225) (5057661382038543963063289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2490133650242034271225 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 1 * 5057661382038543963063289 := rfl
  have hBridge15 : (q11EdgeS003G039082F03LogP0 * (q11EdgeS003G039082F03LogY ^ 2)) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2490133650242034271225 : Int) * 5057661382038543963063289 = (2490133650242034271225 : Int) * 5057661382038543963063289 := rfl
  have hBridge19 : (q11EdgeS003G039082F03LogP0 * (q11EdgeS003G039082F03LogY ^ 2)) = q11EdgeS003G039082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F03LogY ^ 2) 0 q11EdgeS003G039082F03LogP0 q11EdgeS003G039082F03LogP1 q11EdgeS003G039082F03LogP0_exact hBridge19
theorem q11EdgeS003G039082F03LogP2_exact : (q11EdgeS003G039082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082F03LogP2 := by
  have hBridge1 : q11EdgeS003G039082F03LogP2 = N3.frac (6200765596067717866519779030947416863000625) (25579938655364034550990348031499420186752619497521) := rfl
  have hBridge2 : q11EdgeS003G039082F03LogP1 = N3.frac (2490133650242034271225) (5057661382038543963063289) := rfl
  have hBridge3 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hInt4 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49901238965 : Int) * (49901238965 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 2248924494517 * 2248924494517 := rfl
  have hBridge8 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F03LogY ^ 2) = (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) := pow_two q11EdgeS003G039082F03LogY
  have hBridge10 : (q11EdgeS003G039082F03LogY ^ 2) = N3.frac (2490133650242034271225) (5057661382038543963063289) := hBridge9.trans hBridge8
  have hInt11 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25579938655364034550990348031499420186752619497521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2490133650242034271225 : Int) * (2490133650242034271225 : Int) * (25579938655364034550990348031499420186752619497521 : Int) = (6200765596067717866519779030947416863000625 : Int) * 5057661382038543963063289 * 5057661382038543963063289 := rfl
  have hBridge15 : (q11EdgeS003G039082F03LogP1 * (q11EdgeS003G039082F03LogY ^ 2)) = N3.frac (6200765596067717866519779030947416863000625) (25579938655364034550990348031499420186752619497521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25579938655364034550990348031499420186752619497521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25579938655364034550990348031499420186752619497521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6200765596067717866519779030947416863000625 : Int) * 25579938655364034550990348031499420186752619497521 = (6200765596067717866519779030947416863000625 : Int) * 25579938655364034550990348031499420186752619497521 := rfl
  have hBridge19 : (q11EdgeS003G039082F03LogP1 * (q11EdgeS003G039082F03LogY ^ 2)) = q11EdgeS003G039082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F03LogY ^ 2) 1 q11EdgeS003G039082F03LogP1 q11EdgeS003G039082F03LogP2 q11EdgeS003G039082F03LogP1_exact hBridge19
theorem q11EdgeS003G039082F03LogP3_exact : (q11EdgeS003G039082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082F03LogP3 := by
  have hBridge1 : q11EdgeS003G039082F03LogP3 = N3.frac (15440735068031329720208412975098580655938691045263881938594515625) (129374667892149636910951142930477765004510816242717419294286914551101606569) := rfl
  have hBridge2 : q11EdgeS003G039082F03LogP2 = N3.frac (6200765596067717866519779030947416863000625) (25579938655364034550990348031499420186752619497521) := rfl
  have hBridge3 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hInt4 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49901238965 : Int) * (49901238965 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 2248924494517 * 2248924494517 := rfl
  have hBridge8 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F03LogY ^ 2) = (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) := pow_two q11EdgeS003G039082F03LogY
  have hBridge10 : (q11EdgeS003G039082F03LogY ^ 2) = N3.frac (2490133650242034271225) (5057661382038543963063289) := hBridge9.trans hBridge8
  have hInt11 : (25579938655364034550990348031499420186752619497521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129374667892149636910951142930477765004510816242717419294286914551101606569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6200765596067717866519779030947416863000625 : Int) * (2490133650242034271225 : Int) * (129374667892149636910951142930477765004510816242717419294286914551101606569 : Int) = (15440735068031329720208412975098580655938691045263881938594515625 : Int) * 25579938655364034550990348031499420186752619497521 * 5057661382038543963063289 := rfl
  have hBridge15 : (q11EdgeS003G039082F03LogP2 * (q11EdgeS003G039082F03LogY ^ 2)) = N3.frac (15440735068031329720208412975098580655938691045263881938594515625) (129374667892149636910951142930477765004510816242717419294286914551101606569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129374667892149636910951142930477765004510816242717419294286914551101606569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129374667892149636910951142930477765004510816242717419294286914551101606569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15440735068031329720208412975098580655938691045263881938594515625 : Int) * 129374667892149636910951142930477765004510816242717419294286914551101606569 = (15440735068031329720208412975098580655938691045263881938594515625 : Int) * 129374667892149636910951142930477765004510816242717419294286914551101606569 := rfl
  have hBridge19 : (q11EdgeS003G039082F03LogP2 * (q11EdgeS003G039082F03LogY ^ 2)) = q11EdgeS003G039082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F03LogY ^ 2) 2 q11EdgeS003G039082F03LogP2 q11EdgeS003G039082F03LogP3 q11EdgeS003G039082F03LogP2_exact hBridge19
theorem q11EdgeS003G039082F03LogP4_exact : (q11EdgeS003G039082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082F03LogP4 := by
  have hBridge1 : q11EdgeS003G039082F03LogP4 = N3.frac (38449493977377040449905317846687914148133825950357269100342314216085445040078750390625) (654333261612187171990399665440025096391362644543673797307146205230960284797746764825860762525145441) := rfl
  have hBridge2 : q11EdgeS003G039082F03LogP3 = N3.frac (15440735068031329720208412975098580655938691045263881938594515625) (129374667892149636910951142930477765004510816242717419294286914551101606569) := rfl
  have hBridge3 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hInt4 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49901238965 : Int) * (49901238965 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 2248924494517 * 2248924494517 := rfl
  have hBridge8 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F03LogY ^ 2) = (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) := pow_two q11EdgeS003G039082F03LogY
  have hBridge10 : (q11EdgeS003G039082F03LogY ^ 2) = N3.frac (2490133650242034271225) (5057661382038543963063289) := hBridge9.trans hBridge8
  have hInt11 : (129374667892149636910951142930477765004510816242717419294286914551101606569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (654333261612187171990399665440025096391362644543673797307146205230960284797746764825860762525145441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15440735068031329720208412975098580655938691045263881938594515625 : Int) * (2490133650242034271225 : Int) * (654333261612187171990399665440025096391362644543673797307146205230960284797746764825860762525145441 : Int) = (38449493977377040449905317846687914148133825950357269100342314216085445040078750390625 : Int) * 129374667892149636910951142930477765004510816242717419294286914551101606569 * 5057661382038543963063289 := rfl
  have hBridge15 : (q11EdgeS003G039082F03LogP3 * (q11EdgeS003G039082F03LogY ^ 2)) = N3.frac (38449493977377040449905317846687914148133825950357269100342314216085445040078750390625) (654333261612187171990399665440025096391362644543673797307146205230960284797746764825860762525145441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (654333261612187171990399665440025096391362644543673797307146205230960284797746764825860762525145441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (654333261612187171990399665440025096391362644543673797307146205230960284797746764825860762525145441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38449493977377040449905317846687914148133825950357269100342314216085445040078750390625 : Int) * 654333261612187171990399665440025096391362644543673797307146205230960284797746764825860762525145441 = (38449493977377040449905317846687914148133825950357269100342314216085445040078750390625 : Int) * 654333261612187171990399665440025096391362644543673797307146205230960284797746764825860762525145441 := rfl
  have hBridge19 : (q11EdgeS003G039082F03LogP3 * (q11EdgeS003G039082F03LogY ^ 2)) = q11EdgeS003G039082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F03LogY ^ 2) 3 q11EdgeS003G039082F03LogP3 q11EdgeS003G039082F03LogP4 q11EdgeS003G039082F03LogP3_exact hBridge19
theorem q11EdgeS003G039082F03LogP5_exact : (q11EdgeS003G039082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082F03LogP5 := by
  have hBridge1 : q11EdgeS003G039082F03LogP5 = N3.frac (95744378787845002415504849906323295793854220283086802566533337803430301388845892860251208298653605947265625) (3309396068239282717398298023142181282117455516126345840662035419962474937125070008929767992783883174552044356246976612815449) := rfl
  have hBridge2 : q11EdgeS003G039082F03LogP4 = N3.frac (38449493977377040449905317846687914148133825950357269100342314216085445040078750390625) (654333261612187171990399665440025096391362644543673797307146205230960284797746764825860762525145441) := rfl
  have hBridge3 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hInt4 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49901238965 : Int) * (49901238965 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 2248924494517 * 2248924494517 := rfl
  have hBridge8 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F03LogY ^ 2) = (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) := pow_two q11EdgeS003G039082F03LogY
  have hBridge10 : (q11EdgeS003G039082F03LogY ^ 2) = N3.frac (2490133650242034271225) (5057661382038543963063289) := hBridge9.trans hBridge8
  have hInt11 : (654333261612187171990399665440025096391362644543673797307146205230960284797746764825860762525145441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3309396068239282717398298023142181282117455516126345840662035419962474937125070008929767992783883174552044356246976612815449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38449493977377040449905317846687914148133825950357269100342314216085445040078750390625 : Int) * (2490133650242034271225 : Int) * (3309396068239282717398298023142181282117455516126345840662035419962474937125070008929767992783883174552044356246976612815449 : Int) = (95744378787845002415504849906323295793854220283086802566533337803430301388845892860251208298653605947265625 : Int) * 654333261612187171990399665440025096391362644543673797307146205230960284797746764825860762525145441 * 5057661382038543963063289 := rfl
  have hBridge15 : (q11EdgeS003G039082F03LogP4 * (q11EdgeS003G039082F03LogY ^ 2)) = N3.frac (95744378787845002415504849906323295793854220283086802566533337803430301388845892860251208298653605947265625) (3309396068239282717398298023142181282117455516126345840662035419962474937125070008929767992783883174552044356246976612815449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3309396068239282717398298023142181282117455516126345840662035419962474937125070008929767992783883174552044356246976612815449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3309396068239282717398298023142181282117455516126345840662035419962474937125070008929767992783883174552044356246976612815449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95744378787845002415504849906323295793854220283086802566533337803430301388845892860251208298653605947265625 : Int) * 3309396068239282717398298023142181282117455516126345840662035419962474937125070008929767992783883174552044356246976612815449 = (95744378787845002415504849906323295793854220283086802566533337803430301388845892860251208298653605947265625 : Int) * 3309396068239282717398298023142181282117455516126345840662035419962474937125070008929767992783883174552044356246976612815449 := rfl
  have hBridge19 : (q11EdgeS003G039082F03LogP4 * (q11EdgeS003G039082F03LogY ^ 2)) = q11EdgeS003G039082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F03LogY ^ 2) 4 q11EdgeS003G039082F03LogP4 q11EdgeS003G039082F03LogP5 q11EdgeS003G039082F03LogP4_exact hBridge19
theorem q11EdgeS003G039082F03LogP6_exact : (q11EdgeS003G039082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082F03LogP6 := by
  have hBridge1 : q11EdgeS003G039082F03LogP6 = N3.frac (238416299441132472442986322537830067622709825538132586981938555763745234907926887777337702259901925834116555964946011328369140625) (16737804692204014174981400180141887984977088214678970869324353276628163069281727343269463828415007806839042236312939790369629320979256894932863951761) := rfl
  have hBridge2 : q11EdgeS003G039082F03LogP5 = N3.frac (95744378787845002415504849906323295793854220283086802566533337803430301388845892860251208298653605947265625) (3309396068239282717398298023142181282117455516126345840662035419962474937125070008929767992783883174552044356246976612815449) := rfl
  have hBridge3 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hInt4 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49901238965 : Int) * (49901238965 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 2248924494517 * 2248924494517 := rfl
  have hBridge8 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F03LogY ^ 2) = (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) := pow_two q11EdgeS003G039082F03LogY
  have hBridge10 : (q11EdgeS003G039082F03LogY ^ 2) = N3.frac (2490133650242034271225) (5057661382038543963063289) := hBridge9.trans hBridge8
  have hInt11 : (3309396068239282717398298023142181282117455516126345840662035419962474937125070008929767992783883174552044356246976612815449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16737804692204014174981400180141887984977088214678970869324353276628163069281727343269463828415007806839042236312939790369629320979256894932863951761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95744378787845002415504849906323295793854220283086802566533337803430301388845892860251208298653605947265625 : Int) * (2490133650242034271225 : Int) * (16737804692204014174981400180141887984977088214678970869324353276628163069281727343269463828415007806839042236312939790369629320979256894932863951761 : Int) = (238416299441132472442986322537830067622709825538132586981938555763745234907926887777337702259901925834116555964946011328369140625 : Int) * 3309396068239282717398298023142181282117455516126345840662035419962474937125070008929767992783883174552044356246976612815449 * 5057661382038543963063289 := rfl
  have hBridge15 : (q11EdgeS003G039082F03LogP5 * (q11EdgeS003G039082F03LogY ^ 2)) = N3.frac (238416299441132472442986322537830067622709825538132586981938555763745234907926887777337702259901925834116555964946011328369140625) (16737804692204014174981400180141887984977088214678970869324353276628163069281727343269463828415007806839042236312939790369629320979256894932863951761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16737804692204014174981400180141887984977088214678970869324353276628163069281727343269463828415007806839042236312939790369629320979256894932863951761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16737804692204014174981400180141887984977088214678970869324353276628163069281727343269463828415007806839042236312939790369629320979256894932863951761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (238416299441132472442986322537830067622709825538132586981938555763745234907926887777337702259901925834116555964946011328369140625 : Int) * 16737804692204014174981400180141887984977088214678970869324353276628163069281727343269463828415007806839042236312939790369629320979256894932863951761 = (238416299441132472442986322537830067622709825538132586981938555763745234907926887777337702259901925834116555964946011328369140625 : Int) * 16737804692204014174981400180141887984977088214678970869324353276628163069281727343269463828415007806839042236312939790369629320979256894932863951761 := rfl
  have hBridge19 : (q11EdgeS003G039082F03LogP5 * (q11EdgeS003G039082F03LogY ^ 2)) = q11EdgeS003G039082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F03LogY ^ 2) 5 q11EdgeS003G039082F03LogP5 q11EdgeS003G039082F03LogP6 q11EdgeS003G039082F03LogP5_exact hBridge19
def q11EdgeS003G039082F03LogPositive : QI := ⟨((3859418917809 : Rat) / 1099511627776), ((3859418917811 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082F03LogPositive_exact : logPos q11EdgeS003G039082F03LogArgument q11EdgeS003G039082F03LogK = q11EdgeS003G039082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082F03LogArgument q11EdgeS003G039082F03LogK q11EdgeS003G039082F03LogDown q11EdgeS003G039082F03LogUp q11EdgeS003G039082F03LogY q11EdgeS003G039082F03LogH0 q11EdgeS003G039082F03LogP6 q11EdgeS003G039082F03LogPositive
    q11EdgeS003G039082F03LogDown_exact q11EdgeS003G039082F03LogUp_exact q11EdgeS003G039082F03LogY_exact q11EdgeS003G039082F03LogH0_exact q11EdgeS003G039082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F03LogDown = N3.frac (1149412866741) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082F03LogUp = N3.frac (574706433371) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G039082F03LogY = N3.frac (49901238965) (2248924494517) := rfl
  have hBridge7 : q11EdgeS003G039082F03LogH0 = N3.frac (2293787972667020236914758357320320449572109851531130024159417313656514908244660434277645672309438526882582218754238699325167132) (2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157) := rfl
  have hBridge8 : q11EdgeS003G039082F03LogP6 = N3.frac (238416299441132472442986322537830067622709825538132586981938555763745234907926887777337702259901925834116555964946011328369140625) (16737804692204014174981400180141887984977088214678970869324353276628163069281727343269463828415007806839042236312939790369629320979256894932863951761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1149412866741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149412866740 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2248924494517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2248924494516 rfl
  have hInt15 : (0 : Int) * 2248924494517 ≤ (49901238965 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49901238965 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G039082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5157709242785652253535341729334447232679396889292486233500715048009720920044019642939146305412627059164009478824714323278554595307641441169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49901238965 : Int) * (2293787972667020236914758357320320449572109851531130024159417313656514908244660434277645672309438526882582218754238699325167132 : Int) * (5157709242785652253535341729334447232679396889292486233500715048009720920044019642939146305412627059164009478824714323278554595307641441169 : Int) = (114462861759099865216774271123872167804474085700485590472065306623932108365401849016169473851511375354945311794315169941675949292495698380 : Int) * 2248924494517 * 2293411475289822923157020530037531628507396672675557667578790546033995131427673516188329218999231039964566738879154792681106157 := rfl
  have hBridge21 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogH0) = N3.frac (114462861759099865216774271123872167804474085700485590472065306623932108365401849016169473851511375354945311794315169941675949292495698380) (5157709242785652253535341729334447232679396889292486233500715048009720920044019642939146305412627059164009478824714323278554595307641441169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5157709242785652253535341729334447232679396889292486233500715048009720920044019642939146305412627059164009478824714323278554595307641441169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5157709242785652253535341729334447232679396889292486233500715048009720920044019642939146305412627059164009478824714323278554595307641441169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (114462861759099865216774271123872167804474085700485590472065306623932108365401849016169473851511375354945311794315169941675949292495698380 : Int) * (5157709242785652253535341729334447232679396889292486233500715048009720920044019642939146305412627059164009478824714323278554595307641441169 : Int) = (228925723518199730433548542247744335608948171400971180944130613247864216730803698032338947703022750709890623588630339883351898584991396760 : Int) * 1 * 5157709242785652253535341729334447232679396889292486233500715048009720920044019642939146305412627059164009478824714323278554595307641441169 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogH0)) = N3.frac (228925723518199730433548542247744335608948171400971180944130613247864216730803698032338947703022750709890623588630339883351898584991396760) (5157709242785652253535341729334447232679396889292486233500715048009720920044019642939146305412627059164009478824714323278554595307641441169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16737804692204014174981400180141887984977088214678970869324353276628163069281727343269463828415007806839042236312939790369629320979256894932863951761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37642058956739183349108348188002488177952633803023422541725039253958924300750655915726896282439837053292101836880491379883274565271937255879178041365237996994437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49901238965 : Int) * (238416299441132472442986322537830067622709825538132586981938555763745234907926887777337702259901925834116555964946011328369140625 : Int) * (37642058956739183349108348188002488177952633803023422541725039253958924300750655915726896282439837053292101836880491379883274565271937255879178041365237996994437 : Int) = (11897268731562947457598737819186823457002952465031813942839364010113629050520519399725666391975386538511957208869567074620545570059814453125 : Int) * 2248924494517 * 16737804692204014174981400180141887984977088214678970869324353276628163069281727343269463828415007806839042236312939790369629320979256894932863951761 := rfl
  have hBridge31 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogP6) = N3.frac (11897268731562947457598737819186823457002952465031813942839364010113629050520519399725666391975386538511957208869567074620545570059814453125) (37642058956739183349108348188002488177952633803023422541725039253958924300750655915726896282439837053292101836880491379883274565271937255879178041365237996994437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2248924494517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49901238965 : Int) * (49901238965 : Int) * (5057661382038543963063289 : Int) = (2490133650242034271225 : Int) * 2248924494517 * 2248924494517 := rfl
  have hBridge36 : (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) = N3.frac (2490133650242034271225) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G039082F03LogY ^ 2) = (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogY) := pow_two q11EdgeS003G039082F03LogY
  have hBridge38 : (q11EdgeS003G039082F03LogY ^ 2) = N3.frac (2490133650242034271225) (5057661382038543963063289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5057661382038543963063289 - (2490133650242034271225 : Int) * 1) * (5057661382038543963063289 : Int) = (5055171248388301928792064 : Int) * 1 * 5057661382038543963063289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G039082F03LogY ^ 2)) = N3.frac (5055171248388301928792064) (5057661382038543963063289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (37642058956739183349108348188002488177952633803023422541725039253958924300750655915726896282439837053292101836880491379883274565271937255879178041365237996994437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5057661382038543963063289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37623525933155309013161025305121484419621486414861831891663893039310289290162961837106777604363964728951583745487536315554285764518847452027899423706165922496512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5055171248388301928792064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (11897268731562947457598737819186823457002952465031813942839364010113629050520519399725666391975386538511957208869567074620545570059814453125 : Int) * 5057661382038543963063289 * (37623525933155309013161025305121484419621486414861831891663893039310289290162961837106777604363964728951583745487536315554285764518847452027899423706165922496512 : Int) = (11897268731562947457598737819186823457002952465031813942839364010113629050520519399725666391975386538511957208869567074620545570059814453125 : Int) * 37642058956739183349108348188002488177952633803023422541725039253958924300750655915726896282439837053292101836880491379883274565271937255879178041365237996994437 * (5055171248388301928792064 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogP6) / ((1 : Rat) - (q11EdgeS003G039082F03LogY ^ 2))) = N3.frac (11897268731562947457598737819186823457002952465031813942839364010113629050520519399725666391975386538511957208869567074620545570059814453125) (37623525933155309013161025305121484419621486414861831891663893039310289290162961837106777604363964728951583745487536315554285764518847452027899423706165922496512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (37623525933155309013161025305121484419621486414861831891663893039310289290162961837106777604363964728951583745487536315554285764518847452027899423706165922496512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18811762966577654506580512652560742209810743207430915945831946519655144645081480918553388802181982364475791872743768157777142882259423726013949711853082961248256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (11897268731562947457598737819186823457002952465031813942839364010113629050520519399725666391975386538511957208869567074620545570059814453125 : Int) * (18811762966577654506580512652560742209810743207430915945831946519655144645081480918553388802181982364475791872743768157777142882259423726013949711853082961248256 : Int) = (11897268731562947457598737819186823457002952465031813942839364010113629050520519399725666391975386538511957208869567074620545570059814453125 : Int) * 1 * 37623525933155309013161025305121484419621486414861831891663893039310289290162961837106777604363964728951583745487536315554285764518847452027899423706165922496512 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogP6) / ((1 : Rat) - (q11EdgeS003G039082F03LogY ^ 2)))) = N3.frac (11897268731562947457598737819186823457002952465031813942839364010113629050520519399725666391975386538511957208869567074620545570059814453125) (18811762966577654506580512652560742209810743207430915945831946519655144645081480918553388802181982364475791872743768157777142882259423726013949711853082961248256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G039082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G039082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G039082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G039082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((574706433371 : Int) * 1099511627776 - (1149412866741 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G039082F03LogUp - q11EdgeS003G039082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1149412866741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1149412866741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1149412866741 : Int) = (1 : Int) * 1099511627776 * (1149412866741 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G039082F03LogUp - q11EdgeS003G039082F03LogDown) / q11EdgeS003G039082F03LogDown) = N3.frac (1) (1149412866741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5157709242785652253535341729334447232679396889292486233500715048009720920044019642939146305412627059164009478824714323278554595307641441169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18811762966577654506580512652560742209810743207430915945831946519655144645081480918553388802181982364475791872743768157777142882259423726013949711853082961248256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (482835249475493132335566491415725716718475742324060175943019960671148712557091343576203645922670880688211991400423382716280000644658542301024709270895796005371904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((228925723518199730433548542247744335608948171400971180944130613247864216730803698032338947703022750709890623588630339883351898584991396760 : Int) * 18811762966577654506580512652560742209810743207430915945831946519655144645081480918553388802181982364475791872743768157777142882259423726013949711853082961248256 - (11897268731562947457598737819186823457002952465031813942839364010113629050520519399725666391975386538511957208869567074620545570059814453125 : Int) * 5157709242785652253535341729334447232679396889292486233500715048009720920044019642939146305412627059164009478824714323278554595307641441169) * (482835249475493132335566491415725716718475742324060175943019960671148712557091343576203645922670880688211991400423382716280000644658542301024709270895796005371904 : Int) = (21430717324920240407125393955746495169842449790850434339274184692523307529113406277730996086130169115025042921716994406727349363697646520656817587889642150579285 : Int) * 5157709242785652253535341729334447232679396889292486233500715048009720920044019642939146305412627059164009478824714323278554595307641441169 * 18811762966577654506580512652560742209810743207430915945831946519655144645081480918553388802181982364475791872743768157777142882259423726013949711853082961248256 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogP6) / ((1 : Rat) - (q11EdgeS003G039082F03LogY ^ 2))))) = N3.frac (21430717324920240407125393955746495169842449790850434339274184692523307529113406277730996086130169115025042921716994406727349363697646520656817587889642150579285) (482835249475493132335566491415725716718475742324060175943019960671148712557091343576203645922670880688211991400423382716280000644658542301024709270895796005371904) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G039082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (482835249475493132335566491415725716718475742324060175943019960671148712557091343576203645922670880688211991400423382716280000644658542301024709270895796005371904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (46046757648038209184223794118473598167274069054037110895444866244425650840481886251087536422984207218953322544138277312877655090776304464437933852281169510400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((21430717324920240407125393955746495169842449790850434339274184692523307529113406277730996086130169115025042921716994406727349363697646520656817587889642150579285 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 482835249475493132335566491415725716718475742324060175943019960671148712557091343576203645922670880688211991400423382716280000644658542301024709270895796005371904) * (46046757648038209184223794118473598167274069054037110895444866244425650840481886251087536422984207218953322544138277312877655090776304464437933852281169510400000000000000000000 : Int) = (161629693657817804829682919961333796568209846246733681387575913078100238139540992686941422057415704095139058307527480529020074171949384139623469732322058436369358098899461450309 : Int) * 482835249475493132335566491415725716718475742324060175943019960671148712557091343576203645922670880688211991400423382716280000644658542301024709270895796005371904 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogP6) / ((1 : Rat) - (q11EdgeS003G039082F03LogY ^ 2))))) + ((q11EdgeS003G039082F03LogK : Rat) * L2.lo)) = N3.frac (161629693657817804829682919961333796568209846246733681387575913078100238139540992686941422057415704095139058307527480529020074171949384139623469732322058436369358098899461450309) (46046757648038209184223794118473598167274069054037110895444866244425650840481886251087536422984207218953322544138277312877655090776304464437933852281169510400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5157709242785652253535341729334447232679396889292486233500715048009720920044019642939146305412627059164009478824714323278554595307641441169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18811762966577654506580512652560742209810743207430915945831946519655144645081480918553388802181982364475791872743768157777142882259423726013949711853082961248256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1448505748426479397006699474247177150155427226972180527829059882013446137671274030728610937768012642064635974201270148148840001933975626903074127812687388016115712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((228925723518199730433548542247744335608948171400971180944130613247864216730803698032338947703022750709890623588630339883351898584991396760 : Int) * 18811762966577654506580512652560742209810743207430915945831946519655144645081480918553388802181982364475791872743768157777142882259423726013949711853082961248256 + (11897268731562947457598737819186823457002952465031813942839364010113629050520519399725666391975386538511957208869567074620545570059814453125 : Int) * 5157709242785652253535341729334447232679396889292486233500715048009720920044019642939146305412627059164009478824714323278554595307641441169) * (1448505748426479397006699474247177150155427226972180527829059882013446137671274030728610937768012642064635974201270148148840001933975626903074127812687388016115712 : Int) = (64292151974760721223208361251900179417997554996706073830201008757184821934537480890750487132170667332632881389515192747112889501258852891462016781458137877519105 : Int) * 5157709242785652253535341729334447232679396889292486233500715048009720920044019642939146305412627059164009478824714323278554595307641441169 * 18811762966577654506580512652560742209810743207430915945831946519655144645081480918553388802181982364475791872743768157777142882259423726013949711853082961248256 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogP6) / ((1 : Rat) - (q11EdgeS003G039082F03LogY ^ 2))))) = N3.frac (64292151974760721223208361251900179417997554996706073830201008757184821934537480890750487132170667332632881389515192747112889501258852891462016781458137877519105) (1448505748426479397006699474247177150155427226972180527829059882013446137671274030728610937768012642064635974201270148148840001933975626903074127812687388016115712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1448505748426479397006699474247177150155427226972180527829059882013446137671274030728610937768012642064635974201270148148840001933975626903074127812687388016115712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1149412866741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (482835249475493132335566491415725716718475742324060175943019960671148712557091343576203645922670880688211991400423382716280000644658542301024709270895796005371904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((64292151974760721223208361251900179417997554996706073830201008757184821934537480890750487132170667332632881389515192747112889501258852891462016781458137877519105 : Int) * 1149412866741 + (1 : Int) * 1448505748426479397006699474247177150155427226972180527829059882013446137671274030728610937768012642064635974201270148148840001933975626903074127812687388016115712) * (482835249475493132335566491415725716718475742324060175943019960671148712557091343576203645922670880688211991400423382716280000644658542301024709270895796005371904 : Int) = (21430717325340311614042088779814321008633624768228876631969516430436603046719686684907131294662973485631408908887719354209278355898594360276908539928348309566379 : Int) * 1448505748426479397006699474247177150155427226972180527829059882013446137671274030728610937768012642064635974201270148148840001933975626903074127812687388016115712 * 1149412866741 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogP6) / ((1 : Rat) - (q11EdgeS003G039082F03LogY ^ 2))))) + ((q11EdgeS003G039082F03LogUp - q11EdgeS003G039082F03LogDown) / q11EdgeS003G039082F03LogDown)) = N3.frac (21430717325340311614042088779814321008633624768228876631969516430436603046719686684907131294662973485631408908887719354209278355898594360276908539928348309566379) (482835249475493132335566491415725716718475742324060175943019960671148712557091343576203645922670880688211991400423382716280000644658542301024709270895796005371904) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G039082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (482835249475493132335566491415725716718475742324060175943019960671148712557091343576203645922670880688211991400423382716280000644658542301024709270895796005371904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (46046757648038209184223794118473598167274069054037110895444866244425650840481886251087536422984207218953322544138277312877655090776304464437933852281169510400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((21430717325340311614042088779814321008633624768228876631969516430436603046719686684907131294662973485631408908887719354209278355898594360276908539928348309566379 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 482835249475493132335566491415725716718475742324060175943019960671148712557091343576203645922670880688211991400423382716280000644658542301024709270895796005371904) * (46046757648038209184223794118473598167274069054037110895444866244425650840481886251087536422984207218953322544138277312877655090776304464437933852281169510400000000000000000000 : Int) = (161629693657857865942022976482887340755800350648365711004531451870665926882876848191028095676811747976411124826004355772295047941061309718046158307614836343787820618197488391611 : Int) * 482835249475493132335566491415725716718475742324060175943019960671148712557091343576203645922670880688211991400423382716280000644658542301024709270895796005371904 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogP6) / ((1 : Rat) - (q11EdgeS003G039082F03LogY ^ 2))))) + ((q11EdgeS003G039082F03LogUp - q11EdgeS003G039082F03LogDown) / q11EdgeS003G039082F03LogDown)) + ((q11EdgeS003G039082F03LogK : Rat) * L2.hi)) = N3.frac (161629693657857865942022976482887340755800350648365711004531451870665926882876848191028095676811747976411124826004355772295047941061309718046158307614836343787820618197488391611) (46046757648038209184223794118473598167274069054037110895444866244425650840481886251087536422984207218953322544138277312877655090776304464437933852281169510400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (46046757648038209184223794118473598167274069054037110895444866244425650840481886251087536422984207218953322544138277312877655090776304464437933852281169510400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3859418917809 : Int) * 46046757648038209184223794118473598167274069054037110895444866244425650840481886251087536422984207218953322544138277312877655090776304464437933852281169510400000000000000000000 ≤ (161629693657817804829682919961333796568209846246733681387575913078100238139540992686941422057415704095139058307527480529020074171949384139623469732322058436369358098899461450309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38558734660381556243452271115237313056991270995797902585480008966861975458579074187791842280857561802242846995191248918878040596772471499575773826611872175595653399010328182784 rfl
  have hInt114 : (161629693657817804829682919961333796568209846246733681387575913078100238139540992686941422057415704095139058307527480529020074171949384139623469732322058436369358098899461450309 : Int) * 1099511627776 < ((3859418917809 : Int)+1) * 46046757648038209184223794118473598167274069054037110895444866244425650840481886251087536422984207218953322544138277312877655090776304464437933852281169510400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7488022987656652940771523003236285110282798058239208309964857277563675381902812063295694142126645416710475548947028393999614494003832964862160025669297334804346600989671817215 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogP6) / ((1 : Rat) - (q11EdgeS003G039082F03LogY ^ 2))))) + ((q11EdgeS003G039082F03LogK : Rat) * L2.lo))) = N3.frac (3859418917809) 1099511627776 := root129_rdn_cert (3859418917809 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (46046757648038209184223794118473598167274069054037110895444866244425650840481886251087536422984207218953322544138277312877655090776304464437933852281169510400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3859418917811 : Int)-1) * 46046757648038209184223794118473598167274069054037110895444866244425650840481886251087536422984207218953322544138277312877655090776304464437933852281169510400000000000000000000 < (161629693657857865942022976482887340755800350648365711004531451870665926882876848191028095676811747976411124826004355772295047941061309718046158307614836343787820618197488391611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36559635851876093520410275036342708849042957059187018923049180314202682181964719388085999770048093833147803398395377645955668171296825025618412736855453253815068495074752987135 rfl
  have hInt118 : (161629693657857865942022976482887340755800350648365711004531451870665926882876848191028095676811747976411124826004355772295047941061309718046158307614836343787820618197488391611 : Int) * 1099511627776 ≤ (3859418917811 : Int) * 46046757648038209184223794118473598167274069054037110895444866244425650840481886251087536422984207218953322544138277312877655090776304464437933852281169510400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9487121796162115663813519082130889318231111994850091972395685930222968658517166863001536652936113385805519145742899666921986919479479438819521115425716256584931504925247012864 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogP6) / ((1 : Rat) - (q11EdgeS003G039082F03LogY ^ 2))))) + ((q11EdgeS003G039082F03LogUp - q11EdgeS003G039082F03LogDown) / q11EdgeS003G039082F03LogDown)) + ((q11EdgeS003G039082F03LogK : Rat) * L2.hi))) = N3.frac (3859418917811) 1099511627776 := root129_rup_cert (3859418917811 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G039082F03LogPositive.lo = N3.frac (3859418917809) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G039082F03LogPositive.hi = N3.frac (3859418917811) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3859418917809 : Int) * 1099511627776 = (3859418917809 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogP6) / ((1 : Rat) - (q11EdgeS003G039082F03LogY ^ 2))))) + ((q11EdgeS003G039082F03LogK : Rat) * L2.lo))) = q11EdgeS003G039082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3859418917811 : Int) * 1099511627776 = (3859418917811 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082F03LogY * q11EdgeS003G039082F03LogP6) / ((1 : Rat) - (q11EdgeS003G039082F03LogY ^ 2))))) + ((q11EdgeS003G039082F03LogUp - q11EdgeS003G039082F03LogDown) / q11EdgeS003G039082F03LogDown)) + ((q11EdgeS003G039082F03LogK : Rat) * L2.hi))) = q11EdgeS003G039082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G039082F03LogValue : QI := ⟨((3859418917809 : Rat) / 1099511627776), ((3859418917811 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082F03LogValue_exact : logI q11EdgeS003G039082F03LogArgument = q11EdgeS003G039082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082F03LogArgument q11EdgeS003G039082F03LogK q11EdgeS003G039082F03LogPositive q11EdgeS003G039082F03LogValue q11EdgeS003G039082F03LogK_exact q11EdgeS003G039082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F03LogArgument = N3.frac (941666232486579739826042241091362722608117081) (28149506860782284146139968527831702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt7 : (0 : Int) * 28149506860782284146139968527831702025000000 < (941666232486579739826042241091362722608117081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 941666232486579739826042241091362722608117080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082F03LogPositive.lo = N3.frac (3859418917809) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G039082F03LogPositive.hi = N3.frac (3859418917811) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G039082F03LogValue.lo = N3.frac (3859418917809) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G039082F03LogValue.hi = N3.frac (3859418917811) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3859418917809 : Int) * 1099511627776 = (3859418917809 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G039082F03LogPositive.lo = q11EdgeS003G039082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3859418917811 : Int) * 1099511627776 = (3859418917811 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G039082F03LogPositive.hi = q11EdgeS003G039082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082F03AtanMagnitude : Rat := ((30555735341863278024741 : Rat) / 2830772015650000000000)
def q11EdgeS003G039082F03AtanReduced : Rat := ((2830772015650000000000 : Rat) / 30555735341863278024741)
def q11EdgeS003G039082F03AtanRatio : Rat := ((2830772015650000000000 : Rat) / 30555735341863278024741)
def q11EdgeS003G039082F03AtanDown : Rat := ((101861948729 : Rat) / 1099511627776)
def q11EdgeS003G039082F03AtanUp : Rat := ((50930974365 : Rat) / 549755813888)
def q11EdgeS003G039082F03AtanIndex : Nat := 0
theorem q11EdgeS003G039082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082F03AtanArgument = q11EdgeS003G039082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082F03AtanArgument = N3.frac (30555735341863278024741) (2830772015650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (0 : Int) * 2830772015650000000000 ≤ (30555735341863278024741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30555735341863278024741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082F03AtanMagnitude = N3.frac (30555735341863278024741) (2830772015650000000000) := rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30555735341863278024741 : Int) * 2830772015650000000000 = (30555735341863278024741 : Int) * 2830772015650000000000 := rfl
  have hBridge11 : q11EdgeS003G039082F03AtanArgument = q11EdgeS003G039082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082F03AtanMagnitude = q11EdgeS003G039082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G039082F03AtanMagnitude = N3.frac (30555735341863278024741) (2830772015650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (1 : Int) * 2830772015650000000000 < (30555735341863278024741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27724963326213278024740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30555735341863278024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30555735341863278024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2830772015650000000000 * (30555735341863278024741 : Int) = (2830772015650000000000 : Int) * 1 * (30555735341863278024741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082F03AtanMagnitude) = N3.frac (2830772015650000000000) (30555735341863278024741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082F03AtanReduced = N3.frac (2830772015650000000000) (30555735341863278024741) := rfl
  have hInt14 : (30555735341863278024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30555735341863278024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2830772015650000000000 : Int) * 30555735341863278024741 = (2830772015650000000000 : Int) * 30555735341863278024741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082F03AtanMagnitude) = q11EdgeS003G039082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082F03AtanIndex_exact : atIdx q11EdgeS003G039082F03AtanReduced = q11EdgeS003G039082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G039082F03AtanReduced = N3.frac (2830772015650000000000) (30555735341863278024741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (30555735341863278024741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30555735341863278024740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2830772015650000000000 : Int) * 8 < (1 : Int) * 30555735341863278024741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7909559216663278024740 rfl
  have hBridge13 : q11EdgeS003G039082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G039082F03AtanIndex]
theorem q11EdgeS003G039082F03AtanRatio_exact : (q11EdgeS003G039082F03AtanReduced - (q11EdgeS003G039082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082F03AtanReduced * ((q11EdgeS003G039082F03AtanIndex : Rat) / 4)) = q11EdgeS003G039082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G039082F03AtanReduced = N3.frac (2830772015650000000000) (30555735341863278024741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G039082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G039082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G039082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30555735341863278024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30555735341863278024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2830772015650000000000 : Int) * 1 - (0 : Int) * 30555735341863278024741) * (30555735341863278024741 : Int) = (2830772015650000000000 : Int) * 30555735341863278024741 * 1 := rfl
  have hBridge16 : (q11EdgeS003G039082F03AtanReduced - ((q11EdgeS003G039082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2830772015650000000000) (30555735341863278024741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30555735341863278024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2830772015650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 30555735341863278024741 * 1 := rfl
  have hBridge22 : (q11EdgeS003G039082F03AtanReduced * ((q11EdgeS003G039082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082F03AtanReduced * ((q11EdgeS003G039082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30555735341863278024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30555735341863278024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2830772015650000000000 : Int) * 1 * (30555735341863278024741 : Int) = (2830772015650000000000 : Int) * 30555735341863278024741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082F03AtanReduced - ((q11EdgeS003G039082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082F03AtanReduced * ((q11EdgeS003G039082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2830772015650000000000) (30555735341863278024741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082F03AtanRatio = N3.frac (2830772015650000000000) (30555735341863278024741) := rfl
  have hInt35 : (30555735341863278024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (30555735341863278024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2830772015650000000000 : Int) * 30555735341863278024741 = (2830772015650000000000 : Int) * 30555735341863278024741 := rfl
  have hBridge38 : ((q11EdgeS003G039082F03AtanReduced - ((q11EdgeS003G039082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082F03AtanReduced * ((q11EdgeS003G039082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082F03AtanDown_exact : rdn q11EdgeS003G039082F03AtanRatio = q11EdgeS003G039082F03AtanDown := by
  have hBridge1 : q11EdgeS003G039082F03AtanRatio = N3.frac (2830772015650000000000) (30555735341863278024741) := rfl
  have hInt2 : 0 < (30555735341863278024741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101861948729 : Int) * 30555735341863278024741 ≤ (2830772015650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20309533210359864495811 rfl
  have hInt4 : (2830772015650000000000 : Int) * 1099511627776 < ((101861948729 : Int)+1) * 30555735341863278024741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10246202131503413528929 rfl
  have hBridge5 : (rdn q11EdgeS003G039082F03AtanRatio) = N3.frac (101861948729) 1099511627776 := root129_rdn_cert (101861948729 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101861948729 : Int) * 1099511627776 = (101861948729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082F03AtanRatio) = q11EdgeS003G039082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082F03AtanUp_exact : rup q11EdgeS003G039082F03AtanRatio = q11EdgeS003G039082F03AtanUp := by
  have hBridge1 : q11EdgeS003G039082F03AtanRatio = N3.frac (2830772015650000000000) (30555735341863278024741) := rfl
  have hInt2 : 0 < (30555735341863278024741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101861948730 : Int)-1) * 30555735341863278024741 < (2830772015650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20309533210359864495810 rfl
  have hInt4 : (2830772015650000000000 : Int) * 1099511627776 ≤ (101861948730 : Int) * 30555735341863278024741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10246202131503413528930 rfl
  have hBridge5 : (rup q11EdgeS003G039082F03AtanRatio) = N3.frac (101861948730) 1099511627776 := root129_rup_cert (101861948730 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082F03AtanUp = N3.frac (50930974365) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101861948730 : Int) * 549755813888 = (50930974365 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082F03AtanRatio) = q11EdgeS003G039082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082F03AtanH0 : Rat := ((8922028931510222682044630721740802582325074378937141892070861097063327746361862908063750531189465684932086940716339179490293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G039082F03AtanH1 : Rat := ((2454437936593158774160913570234114907050568943811904716033427602162268744882476822001294421730803067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G039082F03AtanH2 : Rat := ((1216968428116888723409503442510975230204753931198179190622623891954702198293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G039082F03AtanH3 : Rat := ((143729584222359097939546070312570154618502157398495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G039082F03AtanH4 : Rat := ((13204801306371096099328967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G039082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082F03AtanP1 : Rat := ((10375856598869424715441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G039082F03AtanP2 : Rat := ((107658400160302185945101443995255663823824481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G039082F03AtanP3 : Rat := ((1117048121726996567636507720257391052776752504451847795349754511121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G039082F03AtanP4 : Rat := ((11590331125075753736401009415215543647827615541667216779754635917053695745258581494919361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G039082F03AtanP5 : Rat := ((120259613687198942995945518886563360284758088936307774904649020928506004420710747522618589950977451824666553201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G039082F03AtanP6 : Rat := ((1247796506253810941232144729186287968130347816597652390206073722244949468179994364030810580492128953343498828372981874439489712676641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G039082F03AtanH6_exact : hsum (-q11EdgeS003G039082F03AtanDown ^ 2) 6 0 = q11EdgeS003G039082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101861948729 : Int) * (101861948729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10375856598869424715441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03AtanDown ^ 2) = (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) := pow_two q11EdgeS003G039082F03AtanDown
  have hBridge8 : (q11EdgeS003G039082F03AtanDown ^ 2) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F03AtanDown ^ 2)) = N3.frac (-10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082F03AtanH5_exact : hsum (-q11EdgeS003G039082F03AtanDown ^ 2) 5 1 = q11EdgeS003G039082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101861948729 : Int) * (101861948729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10375856598869424715441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03AtanDown ^ 2) = (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) := pow_two q11EdgeS003G039082F03AtanDown
  have hBridge8 : (q11EdgeS003G039082F03AtanDown ^ 2) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F03AtanDown ^ 2)) = N3.frac (-10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10375856598869424715441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH6)) = q11EdgeS003G039082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F03AtanDown ^ 2) 5 0 q11EdgeS003G039082F03AtanH6 q11EdgeS003G039082F03AtanH5 q11EdgeS003G039082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_92c7cdc3ff75b319 : q11EdgeS003G039082F03AtanH4 = N3.frac (13204801306371096099328967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F03AtanH4_exact : hsum (-q11EdgeS003G039082F03AtanDown ^ 2) 4 2 = q11EdgeS003G039082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101861948729 : Int) * (101861948729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10375856598869424715441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03AtanDown ^ 2) = (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) := pow_two q11EdgeS003G039082F03AtanDown
  have hBridge8 : (q11EdgeS003G039082F03AtanDown ^ 2) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F03AtanDown ^ 2)) = N3.frac (-10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F03AtanH4 = N3.frac (13204801306371096099328967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92c7cdc3ff75b319
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10375856598869424715441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10375856598869424715441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH5) = N3.frac (-10375856598869424715441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10375856598869424715441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13204801306371096099328967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH5)) = N3.frac (13204801306371096099328967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13204801306371096099328967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13204801306371096099328967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH5)) = q11EdgeS003G039082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F03AtanDown ^ 2) 4 1 q11EdgeS003G039082F03AtanH5 q11EdgeS003G039082F03AtanH4 q11EdgeS003G039082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_39e21445796bbde9 : q11EdgeS003G039082F03AtanH3 = N3.frac (143729584222359097939546070312570154618502157398495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F03AtanH3_exact : hsum (-q11EdgeS003G039082F03AtanDown ^ 2) 3 3 = q11EdgeS003G039082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101861948729 : Int) * (101861948729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10375856598869424715441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03AtanDown ^ 2) = (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) := pow_two q11EdgeS003G039082F03AtanDown
  have hBridge8 : (q11EdgeS003G039082F03AtanDown ^ 2) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F03AtanDown ^ 2)) = N3.frac (-10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F03AtanH3 = N3.frac (143729584222359097939546070312570154618502157398495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39e21445796bbde9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F03AtanH4 = N3.frac (13204801306371096099328967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92c7cdc3ff75b319
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10375856598869424715441 : Int) * (13204801306371096099328967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-137011124771470137516961160905980618205023479447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH4) = N3.frac (-137011124771470137516961160905980618205023479447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-137011124771470137516961160905980618205023479447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143729584222359097939546070312570154618502157398495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH4)) = N3.frac (143729584222359097939546070312570154618502157398495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143729584222359097939546070312570154618502157398495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143729584222359097939546070312570154618502157398495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH4)) = q11EdgeS003G039082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F03AtanDown ^ 2) 3 2 q11EdgeS003G039082F03AtanH4 q11EdgeS003G039082F03AtanH3 q11EdgeS003G039082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e0920c00aca8f00f : q11EdgeS003G039082F03AtanH2 = N3.frac (1216968428116888723409503442510975230204753931198179190622623891954702198293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F03AtanH2_exact : hsum (-q11EdgeS003G039082F03AtanDown ^ 2) 2 4 = q11EdgeS003G039082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101861948729 : Int) * (101861948729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10375856598869424715441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03AtanDown ^ 2) = (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) := pow_two q11EdgeS003G039082F03AtanDown
  have hBridge8 : (q11EdgeS003G039082F03AtanDown ^ 2) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F03AtanDown ^ 2)) = N3.frac (-10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F03AtanH2 = N3.frac (1216968428116888723409503442510975230204753931198179190622623891954702198293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0920c00aca8f00f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F03AtanH3 = N3.frac (143729584222359097939546070312570154618502157398495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39e21445796bbde9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10375856598869424715441 : Int) * (143729584222359097939546070312570154618502157398495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1491317554906323398344345100773460252738481867324949471129841108216661295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH3) = N3.frac (-1491317554906323398344345100773460252738481867324949471129841108216661295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1491317554906323398344345100773460252738481867324949471129841108216661295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216968428116888723409503442510975230204753931198179190622623891954702198293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH3)) = N3.frac (1216968428116888723409503442510975230204753931198179190622623891954702198293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216968428116888723409503442510975230204753931198179190622623891954702198293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216968428116888723409503442510975230204753931198179190622623891954702198293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH3)) = q11EdgeS003G039082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F03AtanDown ^ 2) 2 3 q11EdgeS003G039082F03AtanH3 q11EdgeS003G039082F03AtanH2 q11EdgeS003G039082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8115af2615bc2ea0 : q11EdgeS003G039082F03AtanH1 = N3.frac (2454437936593158774160913570234114907050568943811904716033427602162268744882476822001294421730803067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F03AtanH1_exact : hsum (-q11EdgeS003G039082F03AtanDown ^ 2) 1 5 = q11EdgeS003G039082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101861948729 : Int) * (101861948729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10375856598869424715441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03AtanDown ^ 2) = (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) := pow_two q11EdgeS003G039082F03AtanDown
  have hBridge8 : (q11EdgeS003G039082F03AtanDown ^ 2) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F03AtanDown ^ 2)) = N3.frac (-10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F03AtanH1 = N3.frac (2454437936593158774160913570234114907050568943811904716033427602162268744882476822001294421730803067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8115af2615bc2ea0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F03AtanH2 = N3.frac (1216968428116888723409503442510975230204753931198179190622623891954702198293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0920c00aca8f00f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10375856598869424715441 : Int) * (1216968428116888723409503442510975230204753931198179190622623891954702198293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12627089895492371005336500391717785315554779510029233255405454872395038394163013275226788680942213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH2) = N3.frac (-12627089895492371005336500391717785315554779510029233255405454872395038394163013275226788680942213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12627089895492371005336500391717785315554779510029233255405454872395038394163013275226788680942213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454437936593158774160913570234114907050568943811904716033427602162268744882476822001294421730803067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH2)) = N3.frac (2454437936593158774160913570234114907050568943811904716033427602162268744882476822001294421730803067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454437936593158774160913570234114907050568943811904716033427602162268744882476822001294421730803067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454437936593158774160913570234114907050568943811904716033427602162268744882476822001294421730803067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH2)) = q11EdgeS003G039082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F03AtanDown ^ 2) 1 4 q11EdgeS003G039082F03AtanH2 q11EdgeS003G039082F03AtanH1 q11EdgeS003G039082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_508664b1506078b7 : q11EdgeS003G039082F03AtanH0 = N3.frac (8922028931510222682044630721740802582325074378937141892070861097063327746361862908063750531189465684932086940716339179490293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F03AtanH0_exact : hsum (-q11EdgeS003G039082F03AtanDown ^ 2) 0 6 = q11EdgeS003G039082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101861948729 : Int) * (101861948729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10375856598869424715441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F03AtanDown ^ 2) = (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) := pow_two q11EdgeS003G039082F03AtanDown
  have hBridge8 : (q11EdgeS003G039082F03AtanDown ^ 2) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F03AtanDown ^ 2)) = N3.frac (-10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F03AtanH0 = N3.frac (8922028931510222682044630721740802582325074378937141892070861097063327746361862908063750531189465684932086940716339179490293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_508664b1506078b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F03AtanH1 = N3.frac (2454437936593158774160913570234114907050568943811904716033427602162268744882476822001294421730803067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8115af2615bc2ea0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10375856598869424715441 : Int) * (2454437936593158774160913570234114907050568943811904716033427602162268744882476822001294421730803067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25466896060915581113129209249633562227356193216117579887373573350016263926491831327970617926211900993317550169230885057547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH1) = N3.frac (-25466896060915581113129209249633562227356193216117579887373573350016263926491831327970617926211900993317550169230885057547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25466896060915581113129209249633562227356193216117579887373573350016263926491831327970617926211900993317550169230885057547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8922028931510222682044630721740802582325074378937141892070861097063327746361862908063750531189465684932086940716339179490293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH1)) = N3.frac (8922028931510222682044630721740802582325074378937141892070861097063327746361862908063750531189465684932086940716339179490293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8922028931510222682044630721740802582325074378937141892070861097063327746361862908063750531189465684932086940716339179490293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8922028931510222682044630721740802582325074378937141892070861097063327746361862908063750531189465684932086940716339179490293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082F03AtanDown ^ 2)) * q11EdgeS003G039082F03AtanH1)) = q11EdgeS003G039082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F03AtanDown ^ 2) 0 5 q11EdgeS003G039082F03AtanH1 q11EdgeS003G039082F03AtanH0 q11EdgeS003G039082F03AtanH1_exact hBridge33
theorem q11EdgeS003G039082F03AtanP0_exact : (q11EdgeS003G039082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G039082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aa905fa49ce68744 : q11EdgeS003G039082F03AtanP1 = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F03AtanP1_exact : (q11EdgeS003G039082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G039082F03AtanP1 = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa905fa49ce68744
  have hBridge2 : q11EdgeS003G039082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101861948729 : Int) * (101861948729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10375856598869424715441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F03AtanDown ^ 2) = (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) := pow_two q11EdgeS003G039082F03AtanDown
  have hBridge10 : (q11EdgeS003G039082F03AtanDown ^ 2) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10375856598869424715441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10375856598869424715441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F03AtanP0 * (q11EdgeS003G039082F03AtanDown ^ 2)) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10375856598869424715441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10375856598869424715441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F03AtanP0 * (q11EdgeS003G039082F03AtanDown ^ 2)) = q11EdgeS003G039082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F03AtanDown ^ 2) 0 q11EdgeS003G039082F03AtanP0 q11EdgeS003G039082F03AtanP1 q11EdgeS003G039082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bb28a254d8a1b94f : q11EdgeS003G039082F03AtanP2 = N3.frac (107658400160302185945101443995255663823824481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F03AtanP2_exact : (q11EdgeS003G039082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G039082F03AtanP2 = N3.frac (107658400160302185945101443995255663823824481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb28a254d8a1b94f
  have hBridge2 : q11EdgeS003G039082F03AtanP1 = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa905fa49ce68744
  have hBridge3 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101861948729 : Int) * (101861948729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10375856598869424715441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F03AtanDown ^ 2) = (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) := pow_two q11EdgeS003G039082F03AtanDown
  have hBridge10 : (q11EdgeS003G039082F03AtanDown ^ 2) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10375856598869424715441 : Int) * (10375856598869424715441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (107658400160302185945101443995255663823824481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F03AtanP1 * (q11EdgeS003G039082F03AtanDown ^ 2)) = N3.frac (107658400160302185945101443995255663823824481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107658400160302185945101443995255663823824481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (107658400160302185945101443995255663823824481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F03AtanP1 * (q11EdgeS003G039082F03AtanDown ^ 2)) = q11EdgeS003G039082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F03AtanDown ^ 2) 1 q11EdgeS003G039082F03AtanP1 q11EdgeS003G039082F03AtanP2 q11EdgeS003G039082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d25304b9700f2361 : q11EdgeS003G039082F03AtanP3 = N3.frac (1117048121726996567636507720257391052776752504451847795349754511121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F03AtanP3_exact : (q11EdgeS003G039082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G039082F03AtanP3 = N3.frac (1117048121726996567636507720257391052776752504451847795349754511121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d25304b9700f2361
  have hBridge2 : q11EdgeS003G039082F03AtanP2 = N3.frac (107658400160302185945101443995255663823824481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb28a254d8a1b94f
  have hBridge3 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101861948729 : Int) * (101861948729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10375856598869424715441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F03AtanDown ^ 2) = (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) := pow_two q11EdgeS003G039082F03AtanDown
  have hBridge10 : (q11EdgeS003G039082F03AtanDown ^ 2) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107658400160302185945101443995255663823824481 : Int) * (10375856598869424715441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1117048121726996567636507720257391052776752504451847795349754511121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F03AtanP2 * (q11EdgeS003G039082F03AtanDown ^ 2)) = N3.frac (1117048121726996567636507720257391052776752504451847795349754511121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1117048121726996567636507720257391052776752504451847795349754511121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1117048121726996567636507720257391052776752504451847795349754511121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F03AtanP2 * (q11EdgeS003G039082F03AtanDown ^ 2)) = q11EdgeS003G039082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F03AtanDown ^ 2) 2 q11EdgeS003G039082F03AtanP2 q11EdgeS003G039082F03AtanP3 q11EdgeS003G039082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_55bf108b9982eb6e : q11EdgeS003G039082F03AtanP4 = N3.frac (11590331125075753736401009415215543647827615541667216779754635917053695745258581494919361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F03AtanP4_exact : (q11EdgeS003G039082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G039082F03AtanP4 = N3.frac (11590331125075753736401009415215543647827615541667216779754635917053695745258581494919361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_55bf108b9982eb6e
  have hBridge2 : q11EdgeS003G039082F03AtanP3 = N3.frac (1117048121726996567636507720257391052776752504451847795349754511121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d25304b9700f2361
  have hBridge3 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101861948729 : Int) * (101861948729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10375856598869424715441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F03AtanDown ^ 2) = (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) := pow_two q11EdgeS003G039082F03AtanDown
  have hBridge10 : (q11EdgeS003G039082F03AtanDown ^ 2) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1117048121726996567636507720257391052776752504451847795349754511121 : Int) * (10375856598869424715441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11590331125075753736401009415215543647827615541667216779754635917053695745258581494919361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F03AtanP3 * (q11EdgeS003G039082F03AtanDown ^ 2)) = N3.frac (11590331125075753736401009415215543647827615541667216779754635917053695745258581494919361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11590331125075753736401009415215543647827615541667216779754635917053695745258581494919361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11590331125075753736401009415215543647827615541667216779754635917053695745258581494919361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F03AtanP3 * (q11EdgeS003G039082F03AtanDown ^ 2)) = q11EdgeS003G039082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F03AtanDown ^ 2) 3 q11EdgeS003G039082F03AtanP3 q11EdgeS003G039082F03AtanP4 q11EdgeS003G039082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_378dd8dcc12ebcfb : q11EdgeS003G039082F03AtanP5 = N3.frac (120259613687198942995945518886563360284758088936307774904649020928506004420710747522618589950977451824666553201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F03AtanP5_exact : (q11EdgeS003G039082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G039082F03AtanP5 = N3.frac (120259613687198942995945518886563360284758088936307774904649020928506004420710747522618589950977451824666553201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_378dd8dcc12ebcfb
  have hBridge2 : q11EdgeS003G039082F03AtanP4 = N3.frac (11590331125075753736401009415215543647827615541667216779754635917053695745258581494919361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_55bf108b9982eb6e
  have hBridge3 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101861948729 : Int) * (101861948729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10375856598869424715441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F03AtanDown ^ 2) = (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) := pow_two q11EdgeS003G039082F03AtanDown
  have hBridge10 : (q11EdgeS003G039082F03AtanDown ^ 2) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11590331125075753736401009415215543647827615541667216779754635917053695745258581494919361 : Int) * (10375856598869424715441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (120259613687198942995945518886563360284758088936307774904649020928506004420710747522618589950977451824666553201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F03AtanP4 * (q11EdgeS003G039082F03AtanDown ^ 2)) = N3.frac (120259613687198942995945518886563360284758088936307774904649020928506004420710747522618589950977451824666553201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120259613687198942995945518886563360284758088936307774904649020928506004420710747522618589950977451824666553201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (120259613687198942995945518886563360284758088936307774904649020928506004420710747522618589950977451824666553201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F03AtanP4 * (q11EdgeS003G039082F03AtanDown ^ 2)) = q11EdgeS003G039082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F03AtanDown ^ 2) 4 q11EdgeS003G039082F03AtanP4 q11EdgeS003G039082F03AtanP5 q11EdgeS003G039082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_26f9a63a8e3c1a19 : q11EdgeS003G039082F03AtanP6 = N3.frac (1247796506253810941232144729186287968130347816597652390206073722244949468179994364030810580492128953343498828372981874439489712676641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F03AtanP6_exact : (q11EdgeS003G039082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G039082F03AtanP6 = N3.frac (1247796506253810941232144729186287968130347816597652390206073722244949468179994364030810580492128953343498828372981874439489712676641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_26f9a63a8e3c1a19
  have hBridge2 : q11EdgeS003G039082F03AtanP5 = N3.frac (120259613687198942995945518886563360284758088936307774904649020928506004420710747522618589950977451824666553201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_378dd8dcc12ebcfb
  have hBridge3 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101861948729 : Int) * (101861948729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10375856598869424715441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F03AtanDown ^ 2) = (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanDown) := pow_two q11EdgeS003G039082F03AtanDown
  have hBridge10 : (q11EdgeS003G039082F03AtanDown ^ 2) = N3.frac (10375856598869424715441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120259613687198942995945518886563360284758088936307774904649020928506004420710747522618589950977451824666553201 : Int) * (10375856598869424715441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1247796506253810941232144729186287968130347816597652390206073722244949468179994364030810580492128953343498828372981874439489712676641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F03AtanP5 * (q11EdgeS003G039082F03AtanDown ^ 2)) = N3.frac (1247796506253810941232144729186287968130347816597652390206073722244949468179994364030810580492128953343498828372981874439489712676641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1247796506253810941232144729186287968130347816597652390206073722244949468179994364030810580492128953343498828372981874439489712676641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1247796506253810941232144729186287968130347816597652390206073722244949468179994364030810580492128953343498828372981874439489712676641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F03AtanP5 * (q11EdgeS003G039082F03AtanDown ^ 2)) = q11EdgeS003G039082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F03AtanDown ^ 2) 5 q11EdgeS003G039082F03AtanP5 q11EdgeS003G039082F03AtanP6 q11EdgeS003G039082F03AtanP5_exact hBridge19
def q11EdgeS003G039082F03AtanSeries : QI := ⟨((14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551 : Rat) / (45045 * 2 ^ 520)), ((14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G039082F03AtanShifted : QI := ⟨((14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551 : Rat) / (45045 * 2 ^ 520)), ((14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G039082F03AtanPositive : QI := ⟨((4359848506801916476409335510845434777274262087567917057377387961154978500830105191228495036018563049884454066851622736491200566577824727612627983908240775215144108427630374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4359848506804615374493964446776039366814682155795216798968418282922163325732975561544679107801065319042412911897597941556478777407152631234188791821968395355258577817754374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G039082F03AtanValue : QI := ⟨((203192100375 : Rat) / 137438953472), ((812768401501 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f839f1193d74762e : q11EdgeS003G039082F03AtanSeries.lo = N3.frac (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d0b23990aa97853 : q11EdgeS003G039082F03AtanSeries.hi = N3.frac (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F03AtanSeries_exact : atser q11EdgeS003G039082F03AtanRatio = q11EdgeS003G039082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082F03AtanRatio q11EdgeS003G039082F03AtanDown q11EdgeS003G039082F03AtanUp q11EdgeS003G039082F03AtanH0 q11EdgeS003G039082F03AtanP6 q11EdgeS003G039082F03AtanSeries
    q11EdgeS003G039082F03AtanDown_exact q11EdgeS003G039082F03AtanUp_exact q11EdgeS003G039082F03AtanH0_exact q11EdgeS003G039082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F03AtanDown = N3.frac (101861948729) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082F03AtanUp = N3.frac (50930974365) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G039082F03AtanH0 = N3.frac (8922028931510222682044630721740802582325074378937141892070861097063327746361862908063750531189465684932086940716339179490293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_508664b1506078b7
  have hBridge7 : q11EdgeS003G039082F03AtanP6 = N3.frac (1247796506253810941232144729186287968130347816597652390206073722244949468179994364030810580492128953343498828372981874439489712676641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_26f9a63a8e3c1a19
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (101861948729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101861948729 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G039082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (101861948729 : Int) * (8922028931510222682044630721740802582325074378937141892070861097063327746361862908063750531189465684932086940716339179490293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (908815253580148955377803043467699898268107527998406664923920104703945383366035195822116597271467868983457107802218204033814153919187597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanH0) = N3.frac (908815253580148955377803043467699898268107527998406664923920104703945383366035195822116597271467868983457107802218204033814153919187597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (101861948729 : Int) * (1247796506253810941232144729186287968130347816597652390206073722244949468179994364030810580492128953343498828372981874439489712676641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (127102983744251017956647958491081254899523075283207162992935383239709229506946402852415389126399967033531910781200250183001616725590946897939289 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanP6) = N3.frac (127102983744251017956647958491081254899523075283207162992935383239709229506946402852415389126399967033531910781200250183001616725590946897939289) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (127102983744251017956647958491081254899523075283207162992935383239709229506946402852415389126399967033531910781200250183001616725590946897939289 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (127102983744251017956647958491081254899523075283207162992935383239709229506946402852415389126399967033531910781200250183001616725590946897939289 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanP6) / (13 : Rat)) = N3.frac (127102983744251017956647958491081254899523075283207162992935383239709229506946402852415389126399967033531910781200250183001616725590946897939289) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((908815253580148955377803043467699898268107527998406664923920104703945383366035195822116597271467868983457107802218204033814153919187597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (127102983744251017956647958491081254899523075283207162992935383239709229506946402852415389126399967033531910781200250183001616725590946897939289 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanH0) - ((q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanP6) / (13 : Rat))) = N3.frac (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((908815253580148955377803043467699898268107527998406664923920104703945383366035195822116597271467868983457107802218204033814153919187597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (127102983744251017956647958491081254899523075283207162992935383239709229506946402852415389126399967033531910781200250183001616725590946897939289 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14282972929065002566614602018250165625759504110091582802473450846438074501096033281001559015385213176530376018983995532180785071975257883614568864522485640124321 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanH0) + ((q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanP6) / (13 : Rat))) = N3.frac (14282972929065002566614602018250165625759504110091582802473450846438074501096033281001559015385213176530376018983995532180785071975257883614568864522485640124321) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50930974365 : Int) * 1099511627776 - (101861948729 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G039082F03AtanUp - q11EdgeS003G039082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14282972929065002566614602018250165625759504110091582802473450846438074501096033281001559015385213176530376018983995532180785071975257883614568864522485640124321 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanH0) + ((q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G039082F03AtanUp - q11EdgeS003G039082F03AtanDown)) = N3.frac (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G039082F03AtanSeries.lo = N3.frac (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f839f1193d74762e
  have hBridge52 : q11EdgeS003G039082F03AtanSeries.hi = N3.frac (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d0b23990aa97853
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanH0) - ((q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanP6) / (13 : Rat))) = q11EdgeS003G039082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanH0) + ((q11EdgeS003G039082F03AtanDown * q11EdgeS003G039082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G039082F03AtanUp - q11EdgeS003G039082F03AtanDown)) = q11EdgeS003G039082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ad406e51e7ea0eff : q11EdgeS003G039082F03AtanShifted.lo = N3.frac (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6ff2b19ce631c67 : q11EdgeS003G039082F03AtanShifted.hi = N3.frac (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F03AtanShifted_exact : atanS q11EdgeS003G039082F03AtanReduced = q11EdgeS003G039082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082F03AtanReduced q11EdgeS003G039082F03AtanRatio q11EdgeS003G039082F03AtanIndex q11EdgeS003G039082F03AtanSeries q11EdgeS003G039082F03AtanShifted
    q11EdgeS003G039082F03AtanIndex_exact q11EdgeS003G039082F03AtanRatio_exact q11EdgeS003G039082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F03AtanSeries.lo = N3.frac (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f839f1193d74762e
  have hBridge5 : q11EdgeS003G039082F03AtanSeries.hi = N3.frac (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d0b23990aa97853
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G039082F03AtanSeries.lo) = N3.frac (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G039082F03AtanSeries.hi) = N3.frac (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G039082F03AtanShifted.lo = N3.frac (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad406e51e7ea0eff
  have hBridge17 : q11EdgeS003G039082F03AtanShifted.hi = N3.frac (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6ff2b19ce631c67
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G039082F03AtanSeries.lo) = q11EdgeS003G039082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G039082F03AtanSeries.hi) = q11EdgeS003G039082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G039082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_376ae1c5f07d659f : q11EdgeS003G039082F03AtanPositive.lo = N3.frac (4359848506801916476409335510845434777274262087567917057377387961154978500830105191228495036018563049884454066851622736491200566577824727612627983908240775215144108427630374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32baa19677bf886b : q11EdgeS003G039082F03AtanPositive.hi = N3.frac (4359848506804615374493964446776039366814682155795216798968418282922163325732975561544679107801065319042412911897597941556478777407152631234188791821968395355258577817754374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F03AtanPositive_exact : atanP q11EdgeS003G039082F03AtanMagnitude = q11EdgeS003G039082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082F03AtanMagnitude q11EdgeS003G039082F03AtanReduced q11EdgeS003G039082F03AtanShifted q11EdgeS003G039082F03AtanPositive
    q11EdgeS003G039082F03AtanReduced_exact q11EdgeS003G039082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F03AtanMagnitude = N3.frac (30555735341863278024741) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (1 : Int) * 2830772015650000000000 < (30555735341863278024741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27724963326213278024740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082F03AtanShifted.lo = N3.frac (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad406e51e7ea0eff
  have hBridge24 : q11EdgeS003G039082F03AtanShifted.hi = N3.frac (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6ff2b19ce631c67
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14282972929205621730063585888312749672975537286334028405809794471928525226342358150976695357743532364942871014824889936293148833303583337679042405334107481102241 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4359848506801916476409335510845434777274262087567917057377387961154978500830105191228495036018563049884454066851622736491200566577824727612627983908240775215144108427630374307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082F03AtanShifted.hi) = N3.frac (4359848506801916476409335510845434777274262087567917057377387961154978500830105191228495036018563049884454066851622736491200566577824727612627983908240775215144108427630374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14282972929064121742937254358695726055407160916995129107561738220798533458890182096041075876813445937883730067212453156039071354241489682410660519260482920851551 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4359848506804615374493964446776039366814682155795216798968418282922163325732975561544679107801065319042412911897597941556478777407152631234188791821968395355258577817754374749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082F03AtanShifted.lo) = N3.frac (4359848506804615374493964446776039366814682155795216798968418282922163325732975561544679107801065319042412911897597941556478777407152631234188791821968395355258577817754374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082F03AtanPositive.lo = N3.frac (4359848506801916476409335510845434777274262087567917057377387961154978500830105191228495036018563049884454066851622736491200566577824727612627983908240775215144108427630374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_376ae1c5f07d659f
  have hBridge46 : q11EdgeS003G039082F03AtanPositive.hi = N3.frac (4359848506804615374493964446776039366814682155795216798968418282922163325732975561544679107801065319042412911897597941556478777407152631234188791821968395355258577817754374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32baa19677bf886b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4359848506801916476409335510845434777274262087567917057377387961154978500830105191228495036018563049884454066851622736491200566577824727612627983908240775215144108427630374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4359848506801916476409335510845434777274262087567917057377387961154978500830105191228495036018563049884454066851622736491200566577824727612627983908240775215144108427630374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082F03AtanShifted.hi) = q11EdgeS003G039082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4359848506804615374493964446776039366814682155795216798968418282922163325732975561544679107801065319042412911897597941556478777407152631234188791821968395355258577817754374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4359848506804615374493964446776039366814682155795216798968418282922163325732975561544679107801065319042412911897597941556478777407152631234188791821968395355258577817754374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082F03AtanShifted.lo) = q11EdgeS003G039082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082F03AtanValue_exact : atanI q11EdgeS003G039082F03AtanArgument = q11EdgeS003G039082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082F03AtanArgument q11EdgeS003G039082F03AtanMagnitude q11EdgeS003G039082F03AtanPositive q11EdgeS003G039082F03AtanValue
    q11EdgeS003G039082F03AtanMagnitude_exact q11EdgeS003G039082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F03AtanArgument = N3.frac (30555735341863278024741) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (0 : Int) * 2830772015650000000000 ≤ (30555735341863278024741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30555735341863278024741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082F03AtanPositive.lo = N3.frac (4359848506801916476409335510845434777274262087567917057377387961154978500830105191228495036018563049884454066851622736491200566577824727612627983908240775215144108427630374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_376ae1c5f07d659f
  have hBridge10 : q11EdgeS003G039082F03AtanPositive.hi = N3.frac (4359848506804615374493964446776039366814682155795216798968418282922163325732975561544679107801065319042412911897597941556478777407152631234188791821968395355258577817754374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32baa19677bf886b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1625536803000 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4359848506801916476409335510845434777274262087567917057377387961154978500830105191228495036018563049884454066851622736491200566577824727612627983908240775215144108427630374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 432533788834924607024895354234537255416032209687417808168056217615196039410961535378970631497927806125694291776148791786873448943476581458846749079580063680112748749737951232 rfl
  have hInt13 : (4359848506801916476409335510845434777274262087567917057377387961154978500830105191228495036018563049884454066851622736491200566577824727612627983908240775215144108427630374307 : Int) * 1099511627776 < ((1625536803000 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2516463809818709603669987243637446820815940609592779260677440975902610897770009771115367394678479249051539521954370076185330377478711569142896921425688774719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G039082F03AtanPositive.lo) = N3.frac (1625536803000) 1099511627776 := root129_rdn_cert (1625536803000 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1625536803002 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4359848506804615374493964446776039366814682155795216798968418282922163325732975561544679107801065319042412911897597941556478777407152631234188791821968395355258577817754374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 451006016413180346339878377766166142599377028225137906532990754097931063297450791307332401602531333065611756705075851073903853521257829845421274722172659385878453218101428223 rfl
  have hInt17 : (4359848506804615374493964446776039366814682155795216798968418282922163325732975561544679107801065319042412911897597941556478777407152631234188791821968395355258577817754374749 : Int) * 1099511627776 ≤ (1625536803002 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2497991582240453864355004220105817933632595791055059162312506439419875873883520515187005624573875722111622057025443016898299972900930320756322395783096179014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G039082F03AtanPositive.hi) = N3.frac (1625536803002) 1099511627776 := root129_rup_cert (1625536803002 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082F03AtanValue.lo = N3.frac (203192100375) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G039082F03AtanValue.hi = N3.frac (812768401501) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1625536803000 : Int) * 137438953472 = (203192100375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082F03AtanPositive.lo) = q11EdgeS003G039082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1625536803002 : Int) * 549755813888 = (812768401501 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082F03AtanPositive.hi) = q11EdgeS003G039082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082F03 : EV := ⟨⟨((5648516250525 : Rat) / 1099511627776), ((5648516250533 : Rat) / 1099511627776)⟩, ⟨((3859418917809 : Rat) / 2199023255552), ((3859418917811 : Rat) / 2199023255552)⟩, ⟨((203192100375 : Rat) / 137438953472), ((812768401501 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G039082F03AtU_exact : edge q11EdgeS003G039082F03U q11EdgeS003G039082Y = q11EdgeS003G039082F03 := by
  refine q11Edge082_exact q11EdgeS003G039082F03U q11EdgeS003G039082Y q11EdgeS003G039082F03LogArgument q11EdgeS003G039082F03AtanArgument q11EdgeS003G039082F03LogValue q11EdgeS003G039082F03AtanValue q11EdgeS003G039082F03
    q11EdgeS003G039082F03LogArgument_exact q11EdgeS003G039082F03AtanArgument_exact q11EdgeS003G039082F03LogValue_exact q11EdgeS003G039082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F03U = N3.frac (30555735341863278024741) (5305610884788130045000) := rfl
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
  have hInt18 : (0 : Int) * 5305610884788130045000 ≤ (30555735341863278024741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30555735341863278024741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082F03LogValue.lo = N3.frac (3859418917809) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G039082F03LogValue.hi = N3.frac (3859418917811) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3859418917809 : Int) * (2199023255552 : Int) = (3859418917809 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F03LogValue.lo) = N3.frac (3859418917809) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3859418917811 : Int) * (2199023255552 : Int) = (3859418917811 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F03LogValue.hi) = N3.frac (3859418917811) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082F03AtanValue.lo = N3.frac (203192100375) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G039082F03AtanValue.hi = N3.frac (812768401501) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3859418917809 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1660395662257 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F03LogValue.lo) - (1 : Rat)) = N3.frac (1660395662257) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30555735341863278024741 : Int) * (1660395662257 : Int) * (11667161720558920925322244259840000 : Int) = (50734610418702697812238747525900437 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F03LogValue.lo) - (1 : Rat))) = N3.frac (50734610418702697812238747525900437) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1139371261773332121613500416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (203192100375 : Int) * (1139371261773332121613500416 : Int) = (898735174285462298232421875 : Int) * 1061122176957626009 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082F03AtanValue.lo) = N3.frac (898735174285462298232421875) (1139371261773332121613500416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1139371261773332121613500416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50734610418702697812238747525900437 : Int) * 1139371261773332121613500416 + (898735174285462298232421875 : Int) * 11667161720558920925322244259840000) * (11667161720558920925322244259840000 : Int) = (59937658603385831746138747525900437 : Int) * 11667161720558920925322244259840000 * 1139371261773332121613500416 := rfl
  have hBridge57 : ((q11EdgeS003G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F03AtanValue.lo)) = N3.frac (59937658603385831746138747525900437) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3859418917811 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1660395662259 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F03LogValue.hi) - (1 : Rat)) = N3.frac (1660395662259) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30555735341863278024741 : Int) * (1660395662259 : Int) * (11667161720558920925322244259840000 : Int) = (50734610418763809282922474081949919 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F03LogValue.hi) - (1 : Rat))) = N3.frac (50734610418763809282922474081949919) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (812768401501 : Int) * (4557485047093328486454001664 : Int) = (3594940697146272274204140625 : Int) * 1061122176957626009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082F03AtanValue.hi) = N3.frac (3594940697146272274204140625) (4557485047093328486454001664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50734610418763809282922474081949919 : Int) * 4557485047093328486454001664 + (3594940697146272274204140625 : Int) * 11667161720558920925322244259840000) * (11667161720558920925322244259840000 : Int) = (59937658603458266304885074081949919 : Int) * 11667161720558920925322244259840000 * 4557485047093328486454001664 := rfl
  have hBridge77 : ((q11EdgeS003G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F03AtanValue.hi)) = N3.frac (59937658603458266304885074081949919) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11667161720558920925322244259840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5648516250525 : Int) * 11667161720558920925322244259840000 ≤ (59937658603385831746138747525900437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10642815731504020979041569563738112 rfl
  have hInt80 : (59937658603385831746138747525900437 : Int) * 1099511627776 < ((5648516250525 : Int)+1) * 11667161720558920925322244259840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024345989054899946280674696101887 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F03AtanValue.lo))) = N3.frac (5648516250525) 1099511627776 := root129_rdn_cert (5648516250525 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11667161720558920925322244259840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5648516250533 : Int)-1) * 11667161720558920925322244259840000 < (59937658603458266304885074081949919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8615323282001384004207913566470143 rfl
  have hInt84 : (59937658603458266304885074081949919 : Int) * 1099511627776 ≤ (5648516250533 : Int) * 11667161720558920925322244259840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3051838438557536921114330693369856 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F03AtanValue.hi))) = N3.frac (5648516250533) 1099511627776 := root129_rup_cert (5648516250533 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082F03.g.lo = N3.frac (5648516250525) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5648516250525 : Int) * 1099511627776 = (5648516250525 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F03AtanValue.lo))) = q11EdgeS003G039082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082F03.g.hi = N3.frac (5648516250533) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5648516250533 : Int) * 1099511627776 = (5648516250533 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F03AtanValue.hi))) = q11EdgeS003G039082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082F03.l.lo = N3.frac (3859418917809) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3859418917809 : Int) * 2199023255552 = (3859418917809 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F03LogValue.lo) = q11EdgeS003G039082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082F03.l.hi = N3.frac (3859418917811) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3859418917811 : Int) * 2199023255552 = (3859418917811 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F03LogValue.hi) = q11EdgeS003G039082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082F03.a.lo = N3.frac (203192100375) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (203192100375 : Int) * 137438953472 = (203192100375 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G039082F03AtanValue.lo = q11EdgeS003G039082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082F03.a.hi = N3.frac (812768401501) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (812768401501 : Int) * 549755813888 = (812768401501 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G039082F03AtanValue.hi = q11EdgeS003G039082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082F03_exact : edge (q11EdgeS003G039082X + frequencyEdge 3) q11EdgeS003G039082Y = q11EdgeS003G039082F03 := by
  rw [q11EdgeS003G039082F03U_exact]
  exact q11EdgeS003G039082F03AtU_exact

end Li2Lean.P0.Q11Data
end
