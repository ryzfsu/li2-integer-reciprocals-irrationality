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
def q11EdgeS003G039082F01U : Rat := ((19944513572287017934741 : Rat) / 5305610884788130045000)
def q11EdgeS003G039082F01LogArgument : Rat := ((405796891839728229218703448904566988934737081 : Rat) / 28149506860782284146139968527831702025000000)
def q11EdgeS003G039082F01AtanArgument : Rat := ((19944513572287017934741 : Rat) / 2830772015650000000000)
theorem q11EdgeS003G039082F01U_exact : q11EdgeS003G039082X + frequencyEdge 1 = q11EdgeS003G039082F01U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 2 + (3 : Int) * 5305610884788130045000) * (5305610884788130045000 : Int) = (19944513572287017934741 : Int) * 5305610884788130045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G039082X + frequencyEdge 1) = N3.frac (19944513572287017934741) (5305610884788130045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082F01U = N3.frac (19944513572287017934741) (5305610884788130045000) := rfl
  have hInt9 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19944513572287017934741 : Int) * 5305610884788130045000 = (19944513572287017934741 : Int) * 5305610884788130045000 := rfl
  have hBridge12 : (q11EdgeS003G039082X + frequencyEdge 1) = q11EdgeS003G039082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082F01LogArgument_exact : q11EdgeS003G039082F01U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082F01LogArgument := by
  have hBridge1 : q11EdgeS003G039082F01U = N3.frac (19944513572287017934741) (5305610884788130045000) := rfl
  have hInt2 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19944513572287017934741 : Int) * (19944513572287017934741 : Int) * (28149506860782284146139968527831702025000000 : Int) = (397783621635141065373780948904566988934737081 : Int) * 5305610884788130045000 * 5305610884788130045000 := rfl
  have hBridge6 : (q11EdgeS003G039082F01U * q11EdgeS003G039082F01U) = N3.frac (397783621635141065373780948904566988934737081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01U ^ 2) = (q11EdgeS003G039082F01U * q11EdgeS003G039082F01U) := pow_two q11EdgeS003G039082F01U
  have hBridge8 : (q11EdgeS003G039082F01U ^ 2) = N3.frac (397783621635141065373780948904566988934737081) (28149506860782284146139968527831702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((397783621635141065373780948904566988934737081 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 28149506860782284146139968527831702025000000) * (28149506860782284146139968527831702025000000 : Int) = (405796891839728229218703448904566988934737081 : Int) * 28149506860782284146139968527831702025000000 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082F01U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (405796891839728229218703448904566988934737081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082F01LogArgument = N3.frac (405796891839728229218703448904566988934737081) (28149506860782284146139968527831702025000000) := rfl
  have hInt23 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (405796891839728229218703448904566988934737081 : Int) * 28149506860782284146139968527831702025000000 = (405796891839728229218703448904566988934737081 : Int) * 28149506860782284146139968527831702025000000 := rfl
  have hBridge26 : ((q11EdgeS003G039082F01U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082F01AtanArgument_exact : q11EdgeS003G039082F01U / q11EdgeS003G039082Y = q11EdgeS003G039082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G039082F01U = N3.frac (19944513572287017934741) (5305610884788130045000) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19944513572287017934741 : Int) * 1061122176957626009 * (2830772015650000000000 : Int) = (19944513572287017934741 : Int) * 5305610884788130045000 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082F01U / q11EdgeS003G039082Y) = N3.frac (19944513572287017934741) (2830772015650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082F01AtanArgument = N3.frac (19944513572287017934741) (2830772015650000000000) := rfl
  have hInt10 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19944513572287017934741 : Int) * 2830772015650000000000 = (19944513572287017934741 : Int) * 2830772015650000000000 := rfl
  have hBridge13 : (q11EdgeS003G039082F01U / q11EdgeS003G039082Y) = q11EdgeS003G039082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082F01LogK : Int := 4
def q11EdgeS003G039082F01LogDown : Rat := ((990644355023 : Rat) / 1099511627776)
def q11EdgeS003G039082F01LogUp : Rat := ((61915272189 : Rat) / 68719476736)
def q11EdgeS003G039082F01LogY : Rat := ((-108867272753 : Rat) / 2090155982799)
theorem q11EdgeS003G039082F01LogK_exact : logRed q11EdgeS003G039082F01LogArgument = q11EdgeS003G039082F01LogK := by
  have hBridge1 : q11EdgeS003G039082F01LogArgument = N3.frac (405796891839728229218703448904566988934737081) (28149506860782284146139968527831702025000000) := rfl
  have hInt2 : (28149506860782284146139968527831702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-923748794767646235309595280148654879562679 : Int) * 405796891839728229218703448904566988934737081 + (13316552634875839574197552387222603579064285 : Int) * 28149506860782284146139968527831702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082F01LogArgument.num = (405796891839728229218703448904566988934737081 : Int) ∧ q11EdgeS003G039082F01LogArgument.den = (28149506860782284146139968527831702025000000 : Nat) := N3.canonical hInt2 (-923748794767646235309595280148654879562679) (13316552634875839574197552387222603579064285) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 405796891839728229218703448904566988934737081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (405796891839728229218703448904566988934737081 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 405796891839728229218703448904566988934737081 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (405796891839728229218703448904566988934737081 : Int) * 1 * (450392109772516546338239496445307232400000000 : Int) = (405796891839728229218703448904566988934737081 : Int) * 28149506860782284146139968527831702025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082F01LogArgument / pow2z (4 : Int)) = N3.frac (405796891839728229218703448904566988934737081) (450392109772516546338239496445307232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (450392109772516546338239496445307232400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450392109772516546338239496445307232399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (405796891839728229218703448904566988934737081 : Int) * 3 ≤ (4 : Int) * 450392109772516546338239496445307232400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584177763570881497696847639067527962795788757 rfl
  have hBridge42 : (q11EdgeS003G039082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (450392109772516546338239496445307232400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450392109772516546338239496445307232399999999 rfl
  have hInt45 : (2 : Int) * 450392109772516546338239496445307232400000000 ≤ (405796891839728229218703448904566988934737081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316606455974151594979631353823086502004211243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G039082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G039082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 405796891839728229218703448904566988934737081 : Int) - (Nat.log2 28149506860782284146139968527831702025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G039082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G039082F01LogDown_exact : rdn (q11EdgeS003G039082F01LogArgument / pow2z q11EdgeS003G039082F01LogK) = q11EdgeS003G039082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G039082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G039082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F01LogArgument = N3.frac (405796891839728229218703448904566988934737081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (450392109772516546338239496445307232400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (405796891839728229218703448904566988934737081 : Int) * 1 * (450392109772516546338239496445307232400000000 : Int) = (405796891839728229218703448904566988934737081 : Int) * 28149506860782284146139968527831702025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F01LogArgument / pow2z q11EdgeS003G039082F01LogK) = N3.frac (405796891839728229218703448904566988934737081) (450392109772516546338239496445307232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (450392109772516546338239496445307232400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (990644355023 : Int) * 450392109772516546338239496445307232400000000 ≤ (405796891839728229218703448904566988934737081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98127314873915451920009648092579815696761856 rfl
  have hInt18 : (405796891839728229218703448904566988934737081 : Int) * 1099511627776 < ((990644355023 : Int)+1) * 450392109772516546338239496445307232400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352264794898601094418229848352727416703238143 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082F01LogArgument / pow2z q11EdgeS003G039082F01LogK)) = N3.frac (990644355023) 1099511627776 := root129_rdn_cert (990644355023 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082F01LogDown = N3.frac (990644355023) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990644355023 : Int) * 1099511627776 = (990644355023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082F01LogArgument / pow2z q11EdgeS003G039082F01LogK)) = q11EdgeS003G039082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082F01LogUp_exact : rup (q11EdgeS003G039082F01LogArgument / pow2z q11EdgeS003G039082F01LogK) = q11EdgeS003G039082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G039082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G039082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F01LogArgument = N3.frac (405796891839728229218703448904566988934737081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (450392109772516546338239496445307232400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (405796891839728229218703448904566988934737081 : Int) * 1 * (450392109772516546338239496445307232400000000 : Int) = (405796891839728229218703448904566988934737081 : Int) * 28149506860782284146139968527831702025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F01LogArgument / pow2z q11EdgeS003G039082F01LogK) = N3.frac (405796891839728229218703448904566988934737081) (450392109772516546338239496445307232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (450392109772516546338239496445307232400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((990644355024 : Int)-1) * 450392109772516546338239496445307232400000000 < (405796891839728229218703448904566988934737081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98127314873915451920009648092579815696761855 rfl
  have hInt18 : (405796891839728229218703448904566988934737081 : Int) * 1099511627776 ≤ (990644355024 : Int) * 450392109772516546338239496445307232400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352264794898601094418229848352727416703238144 rfl
  have hBridge19 : (rup (q11EdgeS003G039082F01LogArgument / pow2z q11EdgeS003G039082F01LogK)) = N3.frac (990644355024) 1099511627776 := root129_rup_cert (990644355024 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082F01LogUp = N3.frac (61915272189) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990644355024 : Int) * 68719476736 = (61915272189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082F01LogArgument / pow2z q11EdgeS003G039082F01LogK)) = q11EdgeS003G039082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082F01LogY_exact : logCoordinate q11EdgeS003G039082F01LogDown = q11EdgeS003G039082F01LogY := by
  have hBridge1 : q11EdgeS003G039082F01LogDown = N3.frac (990644355023) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((990644355023 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-108867272753 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082F01LogDown - (1 : Rat)) = N3.frac (-108867272753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((990644355023 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2090155982799 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082F01LogDown + (1 : Rat)) = N3.frac (2090155982799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-108867272753 : Int) * 1099511627776 * (2090155982799 : Int) = (-108867272753 : Int) * 1099511627776 * (2090155982799 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082F01LogDown - (1 : Rat)) / (q11EdgeS003G039082F01LogDown + (1 : Rat))) = N3.frac (-108867272753) (2090155982799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082F01LogDown = ((q11EdgeS003G039082F01LogDown - (1 : Rat)) / (q11EdgeS003G039082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082F01LogDown = N3.frac (-108867272753) (2090155982799) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hInt23 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-108867272753 : Int) * 2090155982799 = (-108867272753 : Int) * 2090155982799 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082F01LogDown = q11EdgeS003G039082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082F01LogH0 : Rat := ((204418241793589681118654597923196658467328107545126147923478354649570447869684975812264823273992447545651806522324582253450884 : Rat) / 204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795)
def q11EdgeS003G039082F01LogH1 : Rat := ((15608297009126235638559432807842970273936598923149814445135243377943281286164423963642012377841996121 : Rat) / 46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795)
def q11EdgeS003G039082F01LogH2 : Rat := ((2144293327623984468139608909732861028678629946346040110274502897311463165984 : Rat) / 10700686981630289233131902340884167884961998781841477709601541072859251910795)
def q11EdgeS003G039082F01LogH3 : Rat := ((70129972445183837221264986453082781563716643849085 : Rat) / 489873854235540620041381669867356819399968339792559)
def q11EdgeS003G039082F01LogH4 : Rat := ((1783812633497224973644796 : Rat) / 16018757452244996474206137)
def q11EdgeS003G039082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082F01LogP1 : Rat := ((11852083076676096199009 : Rat) / 4368752032430453583874401)
def q11EdgeS003G039082F01LogP2 : Rat := ((140471873256431918412502099813682417332582081 : Rat) / 19085994320865218962651233890935979976622143108801)
def q11EdgeS003G039082F01LogP3 : Rat := ((1664884311771546247939376543216486802735526955050974761575603357729 : Rat) / 83381976480236019998430407851045464038664925572790735399492527840461703201)
def q11EdgeS003G039082F01LogP4 : Rat := ((19732347176171072818532041935237973818408969878253571646769971280770310148550394602290561 : Rat) / 364275179216099390814184088220122503901581717509961261737416061719523924492255312785380572923657601)
def q11EdgeS003G039082F01LogP5 : Rat := ((233869418029794527556622470215303547493185835777147899477794239959283467509994076023942688804541354537098254049 : Rat) / 1591427929564301937143488564875546803632216261812823909660123888745106745351531522129453152092758640629425990160653512972001)
def q11EdgeS003G039082F01LogP6 : Rat := ((2771839771583015208405651784554414611585317111860546580846720927651471615997662264610309053294133891630063778903385780966899144037441 : Rat) / 6952554001750632818315923514145019541489760389781646363756860327133590703376356452311746846734235777365850424364173082067354493358832401525813646401)
theorem q11EdgeS003G039082F01LogH6_exact : hsum (q11EdgeS003G039082F01LogY ^ 2) 6 0 = q11EdgeS003G039082F01LogH6 := by
  have hBridge1 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hInt2 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108867272753 : Int) * (-108867272753 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 2090155982799 * 2090155982799 := rfl
  have hBridge6 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01LogY ^ 2) = (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) := pow_two q11EdgeS003G039082F01LogY
  have hBridge8 : (q11EdgeS003G039082F01LogY ^ 2) = N3.frac (11852083076676096199009) (4368752032430453583874401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082F01LogH5_exact : hsum (q11EdgeS003G039082F01LogY ^ 2) 5 1 = q11EdgeS003G039082F01LogH5 := by
  have hBridge1 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hInt2 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108867272753 : Int) * (-108867272753 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 2090155982799 * 2090155982799 := rfl
  have hBridge6 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01LogY ^ 2) = (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) := pow_two q11EdgeS003G039082F01LogY
  have hBridge8 : (q11EdgeS003G039082F01LogY ^ 2) = N3.frac (11852083076676096199009) (4368752032430453583874401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11852083076676096199009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4368752032430453583874401 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH6)) = q11EdgeS003G039082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F01LogY ^ 2) 5 0 q11EdgeS003G039082F01LogH6 q11EdgeS003G039082F01LogH5 q11EdgeS003G039082F01LogH6_exact hBridge32
theorem q11EdgeS003G039082F01LogH4_exact : hsum (q11EdgeS003G039082F01LogY ^ 2) 4 2 = q11EdgeS003G039082F01LogH4 := by
  have hBridge1 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hInt2 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108867272753 : Int) * (-108867272753 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 2090155982799 * 2090155982799 := rfl
  have hBridge6 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01LogY ^ 2) = (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) := pow_two q11EdgeS003G039082F01LogY
  have hBridge8 : (q11EdgeS003G039082F01LogY ^ 2) = N3.frac (11852083076676096199009) (4368752032430453583874401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F01LogH4 = N3.frac (1783812633497224973644796) (16018757452244996474206137) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48056272356734989422618411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11852083076676096199009 : Int) * (1 : Int) * (48056272356734989422618411 : Int) = (11852083076676096199009 : Int) * 4368752032430453583874401 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH5) = N3.frac (11852083076676096199009) (48056272356734989422618411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48056272356734989422618411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16018757452244996474206137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48056272356734989422618411 + (11852083076676096199009 : Int) * 9) * (16018757452244996474206137 : Int) = (1783812633497224973644796 : Int) * 9 * 48056272356734989422618411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH5)) = N3.frac (1783812633497224973644796) (16018757452244996474206137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16018757452244996474206137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16018757452244996474206137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1783812633497224973644796 : Int) * 16018757452244996474206137 = (1783812633497224973644796 : Int) * 16018757452244996474206137 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH5)) = q11EdgeS003G039082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F01LogY ^ 2) 4 1 q11EdgeS003G039082F01LogH5 q11EdgeS003G039082F01LogH4 q11EdgeS003G039082F01LogH5_exact hBridge32
theorem q11EdgeS003G039082F01LogH3_exact : hsum (q11EdgeS003G039082F01LogY ^ 2) 3 3 = q11EdgeS003G039082F01LogH3 := by
  have hBridge1 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hInt2 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108867272753 : Int) * (-108867272753 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 2090155982799 * 2090155982799 := rfl
  have hBridge6 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01LogY ^ 2) = (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) := pow_two q11EdgeS003G039082F01LogY
  have hBridge8 : (q11EdgeS003G039082F01LogY ^ 2) = N3.frac (11852083076676096199009) (4368752032430453583874401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F01LogH3 = N3.frac (70129972445183837221264986453082781563716643849085) (489873854235540620041381669867356819399968339792559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F01LogH4 = N3.frac (1783812633497224973644796) (16018757452244996474206137) := rfl
  have hInt19 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16018757452244996474206137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69981979176505802863054524266765259914281191398937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11852083076676096199009 : Int) * (1783812633497224973644796 : Int) * (69981979176505802863054524266765259914281191398937 : Int) = (21141895525433479744351740902503092776493207164 : Int) * 4368752032430453583874401 * 16018757452244996474206137 := rfl
  have hBridge23 : ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH4) = N3.frac (21141895525433479744351740902503092776493207164) (69981979176505802863054524266765259914281191398937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69981979176505802863054524266765259914281191398937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (489873854235540620041381669867356819399968339792559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69981979176505802863054524266765259914281191398937 + (21141895525433479744351740902503092776493207164 : Int) * 7) * (489873854235540620041381669867356819399968339792559 : Int) = (70129972445183837221264986453082781563716643849085 : Int) * 7 * 69981979176505802863054524266765259914281191398937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH4)) = N3.frac (70129972445183837221264986453082781563716643849085) (489873854235540620041381669867356819399968339792559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (489873854235540620041381669867356819399968339792559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (489873854235540620041381669867356819399968339792559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70129972445183837221264986453082781563716643849085 : Int) * 489873854235540620041381669867356819399968339792559 = (70129972445183837221264986453082781563716643849085 : Int) * 489873854235540620041381669867356819399968339792559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH4)) = q11EdgeS003G039082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F01LogY ^ 2) 3 2 q11EdgeS003G039082F01LogH4 q11EdgeS003G039082F01LogH3 q11EdgeS003G039082F01LogH4_exact hBridge32
theorem q11EdgeS003G039082F01LogH2_exact : hsum (q11EdgeS003G039082F01LogY ^ 2) 2 4 = q11EdgeS003G039082F01LogH2 := by
  have hBridge1 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hInt2 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108867272753 : Int) * (-108867272753 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 2090155982799 * 2090155982799 := rfl
  have hBridge6 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01LogY ^ 2) = (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) := pow_two q11EdgeS003G039082F01LogY
  have hBridge8 : (q11EdgeS003G039082F01LogY ^ 2) = N3.frac (11852083076676096199009) (4368752032430453583874401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F01LogH2 = N3.frac (2144293327623984468139608909732861028678629946346040110274502897311463165984) (10700686981630289233131902340884167884961998781841477709601541072859251910795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F01LogH3 = N3.frac (70129972445183837221264986453082781563716643849085) (489873854235540620041381669867356819399968339792559) := rfl
  have hInt19 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (489873854235540620041381669867356819399968339792559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2140137396326057846626380468176833576992399756368295541920308214571850382159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11852083076676096199009 : Int) * (70129972445183837221264986453082781563716643849085 : Int) * (2140137396326057846626380468176833576992399756368295541920308214571850382159 : Int) = (831186259585324302645688311205490337246037995548913670838936547922556765 : Int) * 4368752032430453583874401 * 489873854235540620041381669867356819399968339792559 := rfl
  have hBridge23 : ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH3) = N3.frac (831186259585324302645688311205490337246037995548913670838936547922556765) (2140137396326057846626380468176833576992399756368295541920308214571850382159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2140137396326057846626380468176833576992399756368295541920308214571850382159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10700686981630289233131902340884167884961998781841477709601541072859251910795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2140137396326057846626380468176833576992399756368295541920308214571850382159 + (831186259585324302645688311205490337246037995548913670838936547922556765 : Int) * 5) * (10700686981630289233131902340884167884961998781841477709601541072859251910795 : Int) = (2144293327623984468139608909732861028678629946346040110274502897311463165984 : Int) * 5 * 2140137396326057846626380468176833576992399756368295541920308214571850382159 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH3)) = N3.frac (2144293327623984468139608909732861028678629946346040110274502897311463165984) (10700686981630289233131902340884167884961998781841477709601541072859251910795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10700686981630289233131902340884167884961998781841477709601541072859251910795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10700686981630289233131902340884167884961998781841477709601541072859251910795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2144293327623984468139608909732861028678629946346040110274502897311463165984 : Int) * 10700686981630289233131902340884167884961998781841477709601541072859251910795 = (2144293327623984468139608909732861028678629946346040110274502897311463165984 : Int) * 10700686981630289233131902340884167884961998781841477709601541072859251910795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH3)) = q11EdgeS003G039082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F01LogY ^ 2) 2 3 q11EdgeS003G039082F01LogH3 q11EdgeS003G039082F01LogH2 q11EdgeS003G039082F01LogH3_exact hBridge32
theorem q11EdgeS003G039082F01LogH1_exact : hsum (q11EdgeS003G039082F01LogY ^ 2) 1 5 = q11EdgeS003G039082F01LogH1 := by
  have hBridge1 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hInt2 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108867272753 : Int) * (-108867272753 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 2090155982799 * 2090155982799 := rfl
  have hBridge6 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01LogY ^ 2) = (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) := pow_two q11EdgeS003G039082F01LogY
  have hBridge8 : (q11EdgeS003G039082F01LogY ^ 2) = N3.frac (11852083076676096199009) (4368752032430453583874401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F01LogH1 = N3.frac (15608297009126235638559432807842970273936598923149814445135243377943281286164423963642012377841996121) (46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F01LogH2 = N3.frac (2144293327623984468139608909732861028678629946346040110274502897311463165984) (10700686981630289233131902340884167884961998781841477709601541072859251910795) := rfl
  have hInt19 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10700686981630289233131902340884167884961998781841477709601541072859251910795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11852083076676096199009 : Int) * (2144293327623984468139608909732861028678629946346040110274502897311463165984 : Int) * (46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795 : Int) = (25414342659761698174891256204396495924492118557027137479111848830313405106835583378510091663309856 : Int) * 4368752032430453583874401 * 10700686981630289233131902340884167884961998781841477709601541072859251910795 := rfl
  have hBridge23 : ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH2) = N3.frac (25414342659761698174891256204396495924492118557027137479111848830313405106835583378510091663309856) (46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795 + (25414342659761698174891256204396495924492118557027137479111848830313405106835583378510091663309856 : Int) * 3) * (46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795 : Int) = (15608297009126235638559432807842970273936598923149814445135243377943281286164423963642012377841996121 : Int) * 3 * 46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH2)) = N3.frac (15608297009126235638559432807842970273936598923149814445135243377943281286164423963642012377841996121) (46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15608297009126235638559432807842970273936598923149814445135243377943281286164423963642012377841996121 : Int) * 46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795 = (15608297009126235638559432807842970273936598923149814445135243377943281286164423963642012377841996121 : Int) * 46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH2)) = q11EdgeS003G039082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F01LogY ^ 2) 1 4 q11EdgeS003G039082F01LogH2 q11EdgeS003G039082F01LogH1 q11EdgeS003G039082F01LogH2_exact hBridge32
theorem q11EdgeS003G039082F01LogH0_exact : hsum (q11EdgeS003G039082F01LogY ^ 2) 0 6 = q11EdgeS003G039082F01LogH0 := by
  have hBridge1 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hInt2 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108867272753 : Int) * (-108867272753 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 2090155982799 * 2090155982799 := rfl
  have hBridge6 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01LogY ^ 2) = (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) := pow_two q11EdgeS003G039082F01LogY
  have hBridge8 : (q11EdgeS003G039082F01LogY ^ 2) = N3.frac (11852083076676096199009) (4368752032430453583874401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F01LogH0 = N3.frac (204418241793589681118654597923196658467328107545126147923478354649570447869684975812264823273992447545651806522324582253450884) (204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F01LogH1 = N3.frac (15608297009126235638559432807842970273936598923149814445135243377943281286164423963642012377841996121) (46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795) := rfl
  have hInt19 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11852083076676096199009 : Int) * (15608297009126235638559432807842970273936598923149814445135243377943281286164423963642012377841996121 : Int) * (204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795 : Int) = (184990832837599185240232097501485334527020612480412850429122260615082216238430472318335422088421998208804451707381422044089 : Int) * 4368752032430453583874401 * 46748647999399421821153624654915721334036320413778361922968394587338903643172765140790506858536058795 := rfl
  have hBridge23 : ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH1) = N3.frac (184990832837599185240232097501485334527020612480412850429122260615082216238430472318335422088421998208804451707381422044089) (204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795 + (184990832837599185240232097501485334527020612480412850429122260615082216238430472318335422088421998208804451707381422044089 : Int) * 1) * (204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795 : Int) = (204418241793589681118654597923196658467328107545126147923478354649570447869684975812264823273992447545651806522324582253450884 : Int) * 1 * 204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH1)) = N3.frac (204418241793589681118654597923196658467328107545126147923478354649570447869684975812264823273992447545651806522324582253450884) (204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (204418241793589681118654597923196658467328107545126147923478354649570447869684975812264823273992447545651806522324582253450884 : Int) * 204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795 = (204418241793589681118654597923196658467328107545126147923478354649570447869684975812264823273992447545651806522324582253450884 : Int) * 204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082F01LogY ^ 2) * q11EdgeS003G039082F01LogH1)) = q11EdgeS003G039082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F01LogY ^ 2) 0 5 q11EdgeS003G039082F01LogH1 q11EdgeS003G039082F01LogH0 q11EdgeS003G039082F01LogH1_exact hBridge32
theorem q11EdgeS003G039082F01LogP0_exact : (q11EdgeS003G039082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082F01LogP0 := by
  have hBridge1 : q11EdgeS003G039082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082F01LogP1_exact : (q11EdgeS003G039082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082F01LogP1 := by
  have hBridge1 : q11EdgeS003G039082F01LogP1 = N3.frac (11852083076676096199009) (4368752032430453583874401) := rfl
  have hBridge2 : q11EdgeS003G039082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hInt4 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108867272753 : Int) * (-108867272753 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 2090155982799 * 2090155982799 := rfl
  have hBridge8 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F01LogY ^ 2) = (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) := pow_two q11EdgeS003G039082F01LogY
  have hBridge10 : (q11EdgeS003G039082F01LogY ^ 2) = N3.frac (11852083076676096199009) (4368752032430453583874401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11852083076676096199009 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 1 * 4368752032430453583874401 := rfl
  have hBridge15 : (q11EdgeS003G039082F01LogP0 * (q11EdgeS003G039082F01LogY ^ 2)) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11852083076676096199009 : Int) * 4368752032430453583874401 = (11852083076676096199009 : Int) * 4368752032430453583874401 := rfl
  have hBridge19 : (q11EdgeS003G039082F01LogP0 * (q11EdgeS003G039082F01LogY ^ 2)) = q11EdgeS003G039082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F01LogY ^ 2) 0 q11EdgeS003G039082F01LogP0 q11EdgeS003G039082F01LogP1 q11EdgeS003G039082F01LogP0_exact hBridge19
theorem q11EdgeS003G039082F01LogP2_exact : (q11EdgeS003G039082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082F01LogP2 := by
  have hBridge1 : q11EdgeS003G039082F01LogP2 = N3.frac (140471873256431918412502099813682417332582081) (19085994320865218962651233890935979976622143108801) := rfl
  have hBridge2 : q11EdgeS003G039082F01LogP1 = N3.frac (11852083076676096199009) (4368752032430453583874401) := rfl
  have hBridge3 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hInt4 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108867272753 : Int) * (-108867272753 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 2090155982799 * 2090155982799 := rfl
  have hBridge8 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F01LogY ^ 2) = (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) := pow_two q11EdgeS003G039082F01LogY
  have hBridge10 : (q11EdgeS003G039082F01LogY ^ 2) = N3.frac (11852083076676096199009) (4368752032430453583874401) := hBridge9.trans hBridge8
  have hInt11 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19085994320865218962651233890935979976622143108801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11852083076676096199009 : Int) * (11852083076676096199009 : Int) * (19085994320865218962651233890935979976622143108801 : Int) = (140471873256431918412502099813682417332582081 : Int) * 4368752032430453583874401 * 4368752032430453583874401 := rfl
  have hBridge15 : (q11EdgeS003G039082F01LogP1 * (q11EdgeS003G039082F01LogY ^ 2)) = N3.frac (140471873256431918412502099813682417332582081) (19085994320865218962651233890935979976622143108801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19085994320865218962651233890935979976622143108801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19085994320865218962651233890935979976622143108801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140471873256431918412502099813682417332582081 : Int) * 19085994320865218962651233890935979976622143108801 = (140471873256431918412502099813682417332582081 : Int) * 19085994320865218962651233890935979976622143108801 := rfl
  have hBridge19 : (q11EdgeS003G039082F01LogP1 * (q11EdgeS003G039082F01LogY ^ 2)) = q11EdgeS003G039082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F01LogY ^ 2) 1 q11EdgeS003G039082F01LogP1 q11EdgeS003G039082F01LogP2 q11EdgeS003G039082F01LogP1_exact hBridge19
theorem q11EdgeS003G039082F01LogP3_exact : (q11EdgeS003G039082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082F01LogP3 := by
  have hBridge1 : q11EdgeS003G039082F01LogP3 = N3.frac (1664884311771546247939376543216486802735526955050974761575603357729) (83381976480236019998430407851045464038664925572790735399492527840461703201) := rfl
  have hBridge2 : q11EdgeS003G039082F01LogP2 = N3.frac (140471873256431918412502099813682417332582081) (19085994320865218962651233890935979976622143108801) := rfl
  have hBridge3 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hInt4 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108867272753 : Int) * (-108867272753 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 2090155982799 * 2090155982799 := rfl
  have hBridge8 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F01LogY ^ 2) = (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) := pow_two q11EdgeS003G039082F01LogY
  have hBridge10 : (q11EdgeS003G039082F01LogY ^ 2) = N3.frac (11852083076676096199009) (4368752032430453583874401) := hBridge9.trans hBridge8
  have hInt11 : (19085994320865218962651233890935979976622143108801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83381976480236019998430407851045464038664925572790735399492527840461703201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140471873256431918412502099813682417332582081 : Int) * (11852083076676096199009 : Int) * (83381976480236019998430407851045464038664925572790735399492527840461703201 : Int) = (1664884311771546247939376543216486802735526955050974761575603357729 : Int) * 19085994320865218962651233890935979976622143108801 * 4368752032430453583874401 := rfl
  have hBridge15 : (q11EdgeS003G039082F01LogP2 * (q11EdgeS003G039082F01LogY ^ 2)) = N3.frac (1664884311771546247939376543216486802735526955050974761575603357729) (83381976480236019998430407851045464038664925572790735399492527840461703201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83381976480236019998430407851045464038664925572790735399492527840461703201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83381976480236019998430407851045464038664925572790735399492527840461703201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1664884311771546247939376543216486802735526955050974761575603357729 : Int) * 83381976480236019998430407851045464038664925572790735399492527840461703201 = (1664884311771546247939376543216486802735526955050974761575603357729 : Int) * 83381976480236019998430407851045464038664925572790735399492527840461703201 := rfl
  have hBridge19 : (q11EdgeS003G039082F01LogP2 * (q11EdgeS003G039082F01LogY ^ 2)) = q11EdgeS003G039082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F01LogY ^ 2) 2 q11EdgeS003G039082F01LogP2 q11EdgeS003G039082F01LogP3 q11EdgeS003G039082F01LogP2_exact hBridge19
theorem q11EdgeS003G039082F01LogP4_exact : (q11EdgeS003G039082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082F01LogP4 := by
  have hBridge1 : q11EdgeS003G039082F01LogP4 = N3.frac (19732347176171072818532041935237973818408969878253571646769971280770310148550394602290561) (364275179216099390814184088220122503901581717509961261737416061719523924492255312785380572923657601) := rfl
  have hBridge2 : q11EdgeS003G039082F01LogP3 = N3.frac (1664884311771546247939376543216486802735526955050974761575603357729) (83381976480236019998430407851045464038664925572790735399492527840461703201) := rfl
  have hBridge3 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hInt4 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108867272753 : Int) * (-108867272753 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 2090155982799 * 2090155982799 := rfl
  have hBridge8 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F01LogY ^ 2) = (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) := pow_two q11EdgeS003G039082F01LogY
  have hBridge10 : (q11EdgeS003G039082F01LogY ^ 2) = N3.frac (11852083076676096199009) (4368752032430453583874401) := hBridge9.trans hBridge8
  have hInt11 : (83381976480236019998430407851045464038664925572790735399492527840461703201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (364275179216099390814184088220122503901581717509961261737416061719523924492255312785380572923657601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1664884311771546247939376543216486802735526955050974761575603357729 : Int) * (11852083076676096199009 : Int) * (364275179216099390814184088220122503901581717509961261737416061719523924492255312785380572923657601 : Int) = (19732347176171072818532041935237973818408969878253571646769971280770310148550394602290561 : Int) * 83381976480236019998430407851045464038664925572790735399492527840461703201 * 4368752032430453583874401 := rfl
  have hBridge15 : (q11EdgeS003G039082F01LogP3 * (q11EdgeS003G039082F01LogY ^ 2)) = N3.frac (19732347176171072818532041935237973818408969878253571646769971280770310148550394602290561) (364275179216099390814184088220122503901581717509961261737416061719523924492255312785380572923657601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (364275179216099390814184088220122503901581717509961261737416061719523924492255312785380572923657601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (364275179216099390814184088220122503901581717509961261737416061719523924492255312785380572923657601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19732347176171072818532041935237973818408969878253571646769971280770310148550394602290561 : Int) * 364275179216099390814184088220122503901581717509961261737416061719523924492255312785380572923657601 = (19732347176171072818532041935237973818408969878253571646769971280770310148550394602290561 : Int) * 364275179216099390814184088220122503901581717509961261737416061719523924492255312785380572923657601 := rfl
  have hBridge19 : (q11EdgeS003G039082F01LogP3 * (q11EdgeS003G039082F01LogY ^ 2)) = q11EdgeS003G039082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F01LogY ^ 2) 3 q11EdgeS003G039082F01LogP3 q11EdgeS003G039082F01LogP4 q11EdgeS003G039082F01LogP3_exact hBridge19
theorem q11EdgeS003G039082F01LogP5_exact : (q11EdgeS003G039082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082F01LogP5 := by
  have hBridge1 : q11EdgeS003G039082F01LogP5 = N3.frac (233869418029794527556622470215303547493185835777147899477794239959283467509994076023942688804541354537098254049) (1591427929564301937143488564875546803632216261812823909660123888745106745351531522129453152092758640629425990160653512972001) := rfl
  have hBridge2 : q11EdgeS003G039082F01LogP4 = N3.frac (19732347176171072818532041935237973818408969878253571646769971280770310148550394602290561) (364275179216099390814184088220122503901581717509961261737416061719523924492255312785380572923657601) := rfl
  have hBridge3 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hInt4 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108867272753 : Int) * (-108867272753 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 2090155982799 * 2090155982799 := rfl
  have hBridge8 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F01LogY ^ 2) = (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) := pow_two q11EdgeS003G039082F01LogY
  have hBridge10 : (q11EdgeS003G039082F01LogY ^ 2) = N3.frac (11852083076676096199009) (4368752032430453583874401) := hBridge9.trans hBridge8
  have hInt11 : (364275179216099390814184088220122503901581717509961261737416061719523924492255312785380572923657601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1591427929564301937143488564875546803632216261812823909660123888745106745351531522129453152092758640629425990160653512972001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19732347176171072818532041935237973818408969878253571646769971280770310148550394602290561 : Int) * (11852083076676096199009 : Int) * (1591427929564301937143488564875546803632216261812823909660123888745106745351531522129453152092758640629425990160653512972001 : Int) = (233869418029794527556622470215303547493185835777147899477794239959283467509994076023942688804541354537098254049 : Int) * 364275179216099390814184088220122503901581717509961261737416061719523924492255312785380572923657601 * 4368752032430453583874401 := rfl
  have hBridge15 : (q11EdgeS003G039082F01LogP4 * (q11EdgeS003G039082F01LogY ^ 2)) = N3.frac (233869418029794527556622470215303547493185835777147899477794239959283467509994076023942688804541354537098254049) (1591427929564301937143488564875546803632216261812823909660123888745106745351531522129453152092758640629425990160653512972001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1591427929564301937143488564875546803632216261812823909660123888745106745351531522129453152092758640629425990160653512972001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1591427929564301937143488564875546803632216261812823909660123888745106745351531522129453152092758640629425990160653512972001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (233869418029794527556622470215303547493185835777147899477794239959283467509994076023942688804541354537098254049 : Int) * 1591427929564301937143488564875546803632216261812823909660123888745106745351531522129453152092758640629425990160653512972001 = (233869418029794527556622470215303547493185835777147899477794239959283467509994076023942688804541354537098254049 : Int) * 1591427929564301937143488564875546803632216261812823909660123888745106745351531522129453152092758640629425990160653512972001 := rfl
  have hBridge19 : (q11EdgeS003G039082F01LogP4 * (q11EdgeS003G039082F01LogY ^ 2)) = q11EdgeS003G039082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F01LogY ^ 2) 4 q11EdgeS003G039082F01LogP4 q11EdgeS003G039082F01LogP5 q11EdgeS003G039082F01LogP4_exact hBridge19
theorem q11EdgeS003G039082F01LogP6_exact : (q11EdgeS003G039082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082F01LogP6 := by
  have hBridge1 : q11EdgeS003G039082F01LogP6 = N3.frac (2771839771583015208405651784554414611585317111860546580846720927651471615997662264610309053294133891630063778903385780966899144037441) (6952554001750632818315923514145019541489760389781646363756860327133590703376356452311746846734235777365850424364173082067354493358832401525813646401) := rfl
  have hBridge2 : q11EdgeS003G039082F01LogP5 = N3.frac (233869418029794527556622470215303547493185835777147899477794239959283467509994076023942688804541354537098254049) (1591427929564301937143488564875546803632216261812823909660123888745106745351531522129453152092758640629425990160653512972001) := rfl
  have hBridge3 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hInt4 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108867272753 : Int) * (-108867272753 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 2090155982799 * 2090155982799 := rfl
  have hBridge8 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F01LogY ^ 2) = (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) := pow_two q11EdgeS003G039082F01LogY
  have hBridge10 : (q11EdgeS003G039082F01LogY ^ 2) = N3.frac (11852083076676096199009) (4368752032430453583874401) := hBridge9.trans hBridge8
  have hInt11 : (1591427929564301937143488564875546803632216261812823909660123888745106745351531522129453152092758640629425990160653512972001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6952554001750632818315923514145019541489760389781646363756860327133590703376356452311746846734235777365850424364173082067354493358832401525813646401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (233869418029794527556622470215303547493185835777147899477794239959283467509994076023942688804541354537098254049 : Int) * (11852083076676096199009 : Int) * (6952554001750632818315923514145019541489760389781646363756860327133590703376356452311746846734235777365850424364173082067354493358832401525813646401 : Int) = (2771839771583015208405651784554414611585317111860546580846720927651471615997662264610309053294133891630063778903385780966899144037441 : Int) * 1591427929564301937143488564875546803632216261812823909660123888745106745351531522129453152092758640629425990160653512972001 * 4368752032430453583874401 := rfl
  have hBridge15 : (q11EdgeS003G039082F01LogP5 * (q11EdgeS003G039082F01LogY ^ 2)) = N3.frac (2771839771583015208405651784554414611585317111860546580846720927651471615997662264610309053294133891630063778903385780966899144037441) (6952554001750632818315923514145019541489760389781646363756860327133590703376356452311746846734235777365850424364173082067354493358832401525813646401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6952554001750632818315923514145019541489760389781646363756860327133590703376356452311746846734235777365850424364173082067354493358832401525813646401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6952554001750632818315923514145019541489760389781646363756860327133590703376356452311746846734235777365850424364173082067354493358832401525813646401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2771839771583015208405651784554414611585317111860546580846720927651471615997662264610309053294133891630063778903385780966899144037441 : Int) * 6952554001750632818315923514145019541489760389781646363756860327133590703376356452311746846734235777365850424364173082067354493358832401525813646401 = (2771839771583015208405651784554414611585317111860546580846720927651471615997662264610309053294133891630063778903385780966899144037441 : Int) * 6952554001750632818315923514145019541489760389781646363756860327133590703376356452311746846734235777365850424364173082067354493358832401525813646401 := rfl
  have hBridge19 : (q11EdgeS003G039082F01LogP5 * (q11EdgeS003G039082F01LogY ^ 2)) = q11EdgeS003G039082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F01LogY ^ 2) 5 q11EdgeS003G039082F01LogP5 q11EdgeS003G039082F01LogP6 q11EdgeS003G039082F01LogP5_exact hBridge19
def q11EdgeS003G039082F01LogPositive : QI := ⟨((2933852090237 : Rat) / 1099511627776), ((2933852090239 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082F01LogPositive_exact : logPos q11EdgeS003G039082F01LogArgument q11EdgeS003G039082F01LogK = q11EdgeS003G039082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082F01LogArgument q11EdgeS003G039082F01LogK q11EdgeS003G039082F01LogDown q11EdgeS003G039082F01LogUp q11EdgeS003G039082F01LogY q11EdgeS003G039082F01LogH0 q11EdgeS003G039082F01LogP6 q11EdgeS003G039082F01LogPositive
    q11EdgeS003G039082F01LogDown_exact q11EdgeS003G039082F01LogUp_exact q11EdgeS003G039082F01LogY_exact q11EdgeS003G039082F01LogH0_exact q11EdgeS003G039082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F01LogDown = N3.frac (990644355023) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082F01LogUp = N3.frac (61915272189) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G039082F01LogY = N3.frac (-108867272753) (2090155982799) := rfl
  have hBridge7 : q11EdgeS003G039082F01LogH0 = N3.frac (204418241793589681118654597923196658467328107545126147923478354649570447869684975812264823273992447545651806522324582253450884) (204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795) := rfl
  have hBridge8 : q11EdgeS003G039082F01LogP6 = N3.frac (2771839771583015208405651784554414611585317111860546580846720927651471615997662264610309053294133891630063778903385780966899144037441) (6952554001750632818315923514145019541489760389781646363756860327133590703376356452311746846734235777365850424364173082067354493358832401525813646401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (990644355023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990644355022 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2090155982799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2090155982798 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-108867272753 : Int) * 1 < (0 : Int) * 2090155982799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108867272752 rfl
  have hBridge16 : q11EdgeS003G039082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G039082F01LogY) = N3.frac (108867272753) (2090155982799) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-108867272753) (2090155982799))
  have hInt18 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (426879351382105578789721075880111213726780315601479582708905002381649544930323972816627164870164772881540131994345887404283429508991719205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-108867272753 : Int) * (204418241793589681118654597923196658467328107545126147923478354649570447869684975812264823273992447545651806522324582253450884 : Int) * (426879351382105578789721075880111213726780315601479582708905002381649544930323972816627164870164772881540131994345887404283429508991719205 : Int) = (-22254456485031431741310864268502197963020796023258565601777542608126451682517362061940042238037078238214520639833094679783220763916963652 : Int) * 2090155982799 * 204233250960752081933414365825695173132801086932645735073049232388955365653446545339946487851904025547443002070617200831406795 := rfl
  have hBridge22 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogH0) = N3.frac (-22254456485031431741310864268502197963020796023258565601777542608126451682517362061940042238037078238214520639833094679783220763916963652) (426879351382105578789721075880111213726780315601479582708905002381649544930323972816627164870164772881540131994345887404283429508991719205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (426879351382105578789721075880111213726780315601479582708905002381649544930323972816627164870164772881540131994345887404283429508991719205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (426879351382105578789721075880111213726780315601479582708905002381649544930323972816627164870164772881540131994345887404283429508991719205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-22254456485031431741310864268502197963020796023258565601777542608126451682517362061940042238037078238214520639833094679783220763916963652 : Int) * (426879351382105578789721075880111213726780315601479582708905002381649544930323972816627164870164772881540131994345887404283429508991719205 : Int) = (-44508912970062863482621728537004395926041592046517131203555085216252903365034724123880084476074156476429041279666189359566441527833927304 : Int) * 1 * 426879351382105578789721075880111213726780315601479582708905002381649544930323972816627164870164772881540131994345887404283429508991719205 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogH0)) = N3.frac (-44508912970062863482621728537004395926041592046517131203555085216252903365034724123880084476074156476429041279666189359566441527833927304) (426879351382105578789721075880111213726780315601479582708905002381649544930323972816627164870164772881540131994345887404283429508991719205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6952554001750632818315923514145019541489760389781646363756860327133590703376356452311746846734235777365850424364173082067354493358832401525813646401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14531922342492214304887302320779097097953590484099078372450485050938482923181418008161404205968285804800306853117329403033432213780359056778312409261408024256399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108867272753 : Int) * (2771839771583015208405651784554414611585317111860546580846720927651471615997662264610309053294133891630063778903385780966899144037441 : Int) * (14531922342492214304887302320779097097953590484099078372450485050938482923181418008161404205968285804800306853117329403033432213780359056778312409261408024256399 : Int) = (301762636440541335275645231095826648089707271746920335916701532916305940140655175971706174960597687514991497192660787051705325178566322991145073 : Int) * 2090155982799 * 6952554001750632818315923514145019541489760389781646363756860327133590703376356452311746846734235777365850424364173082067354493358832401525813646401 := rfl
  have hBridge32 : ((-q11EdgeS003G039082F01LogY) * q11EdgeS003G039082F01LogP6) = N3.frac (301762636440541335275645231095826648089707271746920335916701532916305940140655175971706174960597687514991497192660787051705325178566322991145073) (14531922342492214304887302320779097097953590484099078372450485050938482923181418008161404205968285804800306853117329403033432213780359056778312409261408024256399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2090155982799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-108867272753 : Int) * (-108867272753 : Int) * (4368752032430453583874401 : Int) = (11852083076676096199009 : Int) * 2090155982799 * 2090155982799 := rfl
  have hBridge37 : (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) = N3.frac (11852083076676096199009) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G039082F01LogY ^ 2) = (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogY) := pow_two q11EdgeS003G039082F01LogY
  have hBridge39 : (q11EdgeS003G039082F01LogY ^ 2) = N3.frac (11852083076676096199009) (4368752032430453583874401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4368752032430453583874401 - (11852083076676096199009 : Int) * 1) * (4368752032430453583874401 : Int) = (4356899949353777487675392 : Int) * 1 * 4368752032430453583874401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G039082F01LogY ^ 2)) = N3.frac (4356899949353777487675392) (4368752032430453583874401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14531922342492214304887302320779097097953590484099078372450485050938482923181418008161404205968285804800306853117329403033432213780359056778312409261408024256399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4368752032430453583874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14492498372079500105563740970502748716308726849339407395414691723816103974795144031222838459402645683959333606931684737605449523313262743575636484873440049758208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4356899949353777487675392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (301762636440541335275645231095826648089707271746920335916701532916305940140655175971706174960597687514991497192660787051705325178566322991145073 : Int) * 4368752032430453583874401 * (14492498372079500105563740970502748716308726849339407395414691723816103974795144031222838459402645683959333606931684737605449523313262743575636484873440049758208 : Int) = (301762636440541335275645231095826648089707271746920335916701532916305940140655175971706174960597687514991497192660787051705325178566322991145073 : Int) * 14531922342492214304887302320779097097953590484099078372450485050938482923181418008161404205968285804800306853117329403033432213780359056778312409261408024256399 * (4356899949353777487675392 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G039082F01LogY) * q11EdgeS003G039082F01LogP6) / ((1 : Rat) - (q11EdgeS003G039082F01LogY ^ 2))) = N3.frac (301762636440541335275645231095826648089707271746920335916701532916305940140655175971706174960597687514991497192660787051705325178566322991145073) (14492498372079500105563740970502748716308726849339407395414691723816103974795144031222838459402645683959333606931684737605449523313262743575636484873440049758208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14492498372079500105563740970502748716308726849339407395414691723816103974795144031222838459402645683959333606931684737605449523313262743575636484873440049758208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7246249186039750052781870485251374358154363424669703697707345861908051987397572015611419229701322841979666803465842368802724761656631371787818242436720024879104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (301762636440541335275645231095826648089707271746920335916701532916305940140655175971706174960597687514991497192660787051705325178566322991145073 : Int) * (7246249186039750052781870485251374358154363424669703697707345861908051987397572015611419229701322841979666803465842368802724761656631371787818242436720024879104 : Int) = (301762636440541335275645231095826648089707271746920335916701532916305940140655175971706174960597687514991497192660787051705325178566322991145073 : Int) * 1 * 14492498372079500105563740970502748716308726849339407395414691723816103974795144031222838459402645683959333606931684737605449523313262743575636484873440049758208 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G039082F01LogY) * q11EdgeS003G039082F01LogP6) / ((1 : Rat) - (q11EdgeS003G039082F01LogY ^ 2)))) = N3.frac (301762636440541335275645231095826648089707271746920335916701532916305940140655175971706174960597687514991497192660787051705325178566322991145073) (7246249186039750052781870485251374358154363424669703697707345861908051987397572015611419229701322841979666803465842368802724761656631371787818242436720024879104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G039082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G039082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G039082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G039082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((61915272189 : Int) * 1099511627776 - (990644355023 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G039082F01LogUp - q11EdgeS003G039082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (990644355023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (990644355023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (990644355023 : Int) = (1 : Int) * 1099511627776 * (990644355023 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G039082F01LogUp - q11EdgeS003G039082F01LogDown) / q11EdgeS003G039082F01LogDown) = N3.frac (1) (990644355023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (426879351382105578789721075880111213726780315601479582708905002381649544930323972816627164870164772881540131994345887404283429508991719205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7246249186039750052781870485251374358154363424669703697707345861908051987397572015611419229701322841979666803465842368802724761656631371787818242436720024879104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-44508912970062863482621728537004395926041592046517131203555085216252903365034724123880084476074156476429041279666189359566441527833927304 : Int) * 7246249186039750052781870485251374358154363424669703697707345861908051987397572015611419229701322841979666803465842368802724761656631371787818242436720024879104 - (301762636440541335275645231095826648089707271746920335916701532916305940140655175971706174960597687514991497192660787051705325178566322991145073 : Int) * 426879351382105578789721075880111213726780315601479582708905002381649544930323972816627164870164772881540131994345887404283429508991719205) * (2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040 : Int) = (-290881320997587985944525151517537548137842286400382214287358462733090173580985169390597232672830683271588191387865242481307374384174487919229893139009276907407857 : Int) * 426879351382105578789721075880111213726780315601479582708905002381649544930323972816627164870164772881540131994345887404283429508991719205 * 7246249186039750052781870485251374358154363424669703697707345861908051987397572015611419229701322841979666803465842368802724761656631371787818242436720024879104 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F01LogY) * q11EdgeS003G039082F01LogP6) / ((1 : Rat) - (q11EdgeS003G039082F01LogY ^ 2))))) = N3.frac (-290881320997587985944525151517537548137842286400382214287358462733090173580985169390597232672830683271588191387865242481307374384174487919229893139009276907407857) (2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G039082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (266056626951723458320714963609865105427687637185844032632572951968631745829397699929275169700146607795922443326411181639580634425907428563910486539663048704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-290881320997587985944525151517537548137842286400382214287358462733090173580985169390597232672830683271588191387865242481307374384174487919229893139009276907407857 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040) * (266056626951723458320714963609865105427687637185844032632572951968631745829397699929275169700146607795922443326411181639580634425907428563910486539663048704000000000000000000000 : Int) = (709924998867732916623035708292337913504301420961299325127874230749523535237948917499937393036728204835755532438391650115654675084127418387988331332123835901286646467817757991647 : Int) * 2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F01LogY) * q11EdgeS003G039082F01LogP6) / ((1 : Rat) - (q11EdgeS003G039082F01LogY ^ 2))))) + ((q11EdgeS003G039082F01LogK : Rat) * L2.lo)) = N3.frac (709924998867732916623035708292337913504301420961299325127874230749523535237948917499937393036728204835755532438391650115654675084127418387988331332123835901286646467817757991647) (266056626951723458320714963609865105427687637185844032632572951968631745829397699929275169700146607795922443326411181639580634425907428563910486539663048704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (426879351382105578789721075880111213726780315601479582708905002381649544930323972816627164870164772881540131994345887404283429508991719205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7246249186039750052781870485251374358154363424669703697707345861908051987397572015611419229701322841979666803465842368802724761656631371787818242436720024879104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-44508912970062863482621728537004395926041592046517131203555085216252903365034724123880084476074156476429041279666189359566441527833927304 : Int) * 7246249186039750052781870485251374358154363424669703697707345861908051987397572015611419229701322841979666803465842368802724761656631371787818242436720024879104 + (301762636440541335275645231095826648089707271746920335916701532916305940140655175971706174960597687514991497192660787051705325178566322991145073 : Int) * 426879351382105578789721075880111213726780315601479582708905002381649544930323972816627164870164772881540131994345887404283429508991719205) * (2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040 : Int) = (-290881320997587753587295092300709385891014342613863185212759217604431517720804823835023324368345185057833471727645855937854536035368458106129505642940573725701647 : Int) * 426879351382105578789721075880111213726780315601479582708905002381649544930323972816627164870164772881540131994345887404283429508991719205 * 7246249186039750052781870485251374358154363424669703697707345861908051987397572015611419229701322841979666803465842368802724761656631371787818242436720024879104 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F01LogY) * q11EdgeS003G039082F01LogP6) / ((1 : Rat) - (q11EdgeS003G039082F01LogY ^ 2))))) = N3.frac (-290881320997587753587295092300709385891014342613863185212759217604431517720804823835023324368345185057833471727645855937854536035368458106129505642940573725701647) (2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (990644355023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-290881320997587753587295092300709385891014342613863185212759217604431517720804823835023324368345185057833471727645855937854536035368458106129505642940573725701647 : Int) * 990644355023 + (1 : Int) * 2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040) * (2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040 : Int) = (-290881320994771600724282480418949124850066612059291325651975990657441733544369643947393463409217315600206502968875962742548697172038928772283734217271008101873167 : Int) * 2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040 * 990644355023 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F01LogY) * q11EdgeS003G039082F01LogP6) / ((1 : Rat) - (q11EdgeS003G039082F01LogY ^ 2))))) + ((q11EdgeS003G039082F01LogUp - q11EdgeS003G039082F01LogDown) / q11EdgeS003G039082F01LogDown)) = N3.frac (-290881320994771600724282480418949124850066612059291325651975990657441733544369643947393463409217315600206502968875962742548697172038928772283734217271008101873167) (2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G039082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (266056626951723458320714963609865105427687637185844032632572951968631745829397699929275169700146607795922443326411181639580634425907428563910486539663048704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-290881320994771600724282480418949124850066612059291325651975990657441733544369643947393463409217315600206502968875962742548697172038928772283734217271008101873167 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040) * (266056626951723458320714963609865105427687637185844032632572951968631745829397699929275169700146607795922443326411181639580634425907428563910486539663048704000000000000000000000 : Int) = (709924998868001508049065094321113094165413229250672532711009853894592636927391059802502220891285778972053070626632589915479138364754951003163803120023757425152148834203460967713 : Int) * 2789805936625303770321020136821779127889429918497835923617328156834600015148065226010396403435009294162171719334349311989049033237803078138310023338137209578455040 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F01LogY) * q11EdgeS003G039082F01LogP6) / ((1 : Rat) - (q11EdgeS003G039082F01LogY ^ 2))))) + ((q11EdgeS003G039082F01LogUp - q11EdgeS003G039082F01LogDown) / q11EdgeS003G039082F01LogDown)) + ((q11EdgeS003G039082F01LogK : Rat) * L2.hi)) = N3.frac (709924998868001508049065094321113094165413229250672532711009853894592636927391059802502220891285778972053070626632589915479138364754951003163803120023757425152148834203460967713) (266056626951723458320714963609865105427687637185844032632572951968631745829397699929275169700146607795922443326411181639580634425907428563910486539663048704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (266056626951723458320714963609865105427687637185844032632572951968631745829397699929275169700146607795922443326411181639580634425907428563910486539663048704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2933852090237 : Int) * 266056626951723458320714963609865105427687637185844032632572951968631745829397699929275169700146607795922443326411181639580634425907428563910486539663048704000000000000000000000 ≤ (709924998867732916623035708292337913504301420961299325127874230749523535237948917499937393036728204835755532438391650115654675084127418387988331332123835901286646467817757991647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216358195194134699995429993124199527695824105171861857452803207406360627629231702784902444839820319401957133057409379098257734675104032123412645130454807754543887914625581187072 rfl
  have hInt115 : (709924998867732916623035708292337913504301420961299325127874230749523535237948917499937393036728204835755532438391650115654675084127418387988331332123835901286646467817757991647 : Int) * 1099511627776 < ((2933852090237 : Int)+1) * 266056626951723458320714963609865105427687637185844032632572951968631745829397699929275169700146607795922443326411181639580634425907428563910486539663048704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49698431757588758325284970485665577731863532013982175179769744562271118200165997144372724860326288393965310269001802541322899750803396440497841409208240949456112085374418812927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F01LogY) * q11EdgeS003G039082F01LogP6) / ((1 : Rat) - (q11EdgeS003G039082F01LogY ^ 2))))) + ((q11EdgeS003G039082F01LogK : Rat) * L2.lo))) = N3.frac (2933852090237) 1099511627776 := root129_rdn_cert (2933852090237 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (266056626951723458320714963609865105427687637185844032632572951968631745829397699929275169700146607795922443326411181639580634425907428563910486539663048704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2933852090239 : Int)-1) * 266056626951723458320714963609865105427687637185844032632572951968631745829397699929275169700146607795922443326411181639580634425907428563910486539663048704000000000000000000000 < (709924998868001508049065094321113094165413229250672532711009853894592636927391059802502220891285778972053070626632589915479138364754951003163803120023757425152148834203460967713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245620964282658570583186293761854576451721980481813675227258841998330398265516576985451394049977210820352311120017418206996572723309788942109893878808697607268112983000809996287 rfl
  have hInt119 : (709924998868001508049065094321113094165413229250672532711009853894592636927391059802502220891285778972053070626632589915479138364754951003163803120023757425152148834203460967713 : Int) * 1099511627776 ≤ (2933852090239 : Int) * 266056626951723458320714963609865105427687637185844032632572951968631745829397699929275169700146607795922443326411181639580634425907428563910486539663048704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20435662669064887737528669848010528975965656704030357405314109970301347563881122943823775650169396975570132206393763432584061702597639621800592660854351096731887016999190003712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F01LogY) * q11EdgeS003G039082F01LogP6) / ((1 : Rat) - (q11EdgeS003G039082F01LogY ^ 2))))) + ((q11EdgeS003G039082F01LogUp - q11EdgeS003G039082F01LogDown) / q11EdgeS003G039082F01LogDown)) + ((q11EdgeS003G039082F01LogK : Rat) * L2.hi))) = N3.frac (2933852090239) 1099511627776 := root129_rup_cert (2933852090239 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G039082F01LogPositive.lo = N3.frac (2933852090237) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G039082F01LogPositive.hi = N3.frac (2933852090239) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2933852090237 : Int) * 1099511627776 = (2933852090237 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F01LogY) * q11EdgeS003G039082F01LogP6) / ((1 : Rat) - (q11EdgeS003G039082F01LogY ^ 2))))) + ((q11EdgeS003G039082F01LogK : Rat) * L2.lo))) = q11EdgeS003G039082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2933852090239 : Int) * 1099511627776 = (2933852090239 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G039082F01LogY * q11EdgeS003G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F01LogY) * q11EdgeS003G039082F01LogP6) / ((1 : Rat) - (q11EdgeS003G039082F01LogY ^ 2))))) + ((q11EdgeS003G039082F01LogUp - q11EdgeS003G039082F01LogDown) / q11EdgeS003G039082F01LogDown)) + ((q11EdgeS003G039082F01LogK : Rat) * L2.hi))) = q11EdgeS003G039082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G039082F01LogValue : QI := ⟨((2933852090237 : Rat) / 1099511627776), ((2933852090239 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082F01LogValue_exact : logI q11EdgeS003G039082F01LogArgument = q11EdgeS003G039082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082F01LogArgument q11EdgeS003G039082F01LogK q11EdgeS003G039082F01LogPositive q11EdgeS003G039082F01LogValue q11EdgeS003G039082F01LogK_exact q11EdgeS003G039082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F01LogArgument = N3.frac (405796891839728229218703448904566988934737081) (28149506860782284146139968527831702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt7 : (0 : Int) * 28149506860782284146139968527831702025000000 < (405796891839728229218703448904566988934737081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405796891839728229218703448904566988934737080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082F01LogPositive.lo = N3.frac (2933852090237) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G039082F01LogPositive.hi = N3.frac (2933852090239) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G039082F01LogValue.lo = N3.frac (2933852090237) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G039082F01LogValue.hi = N3.frac (2933852090239) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2933852090237 : Int) * 1099511627776 = (2933852090237 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G039082F01LogPositive.lo = q11EdgeS003G039082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2933852090239 : Int) * 1099511627776 = (2933852090239 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G039082F01LogPositive.hi = q11EdgeS003G039082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082F01AtanMagnitude : Rat := ((19944513572287017934741 : Rat) / 2830772015650000000000)
def q11EdgeS003G039082F01AtanReduced : Rat := ((2830772015650000000000 : Rat) / 19944513572287017934741)
def q11EdgeS003G039082F01AtanRatio : Rat := ((-8621425509687017934741 : Rat) / 82608826304798071738964)
def q11EdgeS003G039082F01AtanDown : Rat := ((-28687484195 : Rat) / 274877906944)
def q11EdgeS003G039082F01AtanUp : Rat := ((-114749936779 : Rat) / 1099511627776)
def q11EdgeS003G039082F01AtanIndex : Nat := 1
theorem q11EdgeS003G039082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082F01AtanArgument = q11EdgeS003G039082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082F01AtanArgument = N3.frac (19944513572287017934741) (2830772015650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (0 : Int) * 2830772015650000000000 ≤ (19944513572287017934741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19944513572287017934741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082F01AtanMagnitude = N3.frac (19944513572287017934741) (2830772015650000000000) := rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19944513572287017934741 : Int) * 2830772015650000000000 = (19944513572287017934741 : Int) * 2830772015650000000000 := rfl
  have hBridge11 : q11EdgeS003G039082F01AtanArgument = q11EdgeS003G039082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082F01AtanMagnitude = q11EdgeS003G039082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G039082F01AtanMagnitude = N3.frac (19944513572287017934741) (2830772015650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (1 : Int) * 2830772015650000000000 < (19944513572287017934741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17113741556637017934740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19944513572287017934741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19944513572287017934741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2830772015650000000000 * (19944513572287017934741 : Int) = (2830772015650000000000 : Int) * 1 * (19944513572287017934741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082F01AtanMagnitude) = N3.frac (2830772015650000000000) (19944513572287017934741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082F01AtanReduced = N3.frac (2830772015650000000000) (19944513572287017934741) := rfl
  have hInt14 : (19944513572287017934741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19944513572287017934741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2830772015650000000000 : Int) * 19944513572287017934741 = (2830772015650000000000 : Int) * 19944513572287017934741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082F01AtanMagnitude) = q11EdgeS003G039082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082F01AtanIndex_exact : atIdx q11EdgeS003G039082F01AtanReduced = q11EdgeS003G039082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G039082F01AtanReduced = N3.frac (2830772015650000000000) (19944513572287017934741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (19944513572287017934741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19944513572287017934740 rfl
  have hInt12 : (1 : Int) * 19944513572287017934741 ≤ (2830772015650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2701662552912982065259 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (19944513572287017934741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19944513572287017934740 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2830772015650000000000 : Int) * 8 < (3 : Int) * 19944513572287017934741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37187364591661053804222 rfl
  have hBridge25 : q11EdgeS003G039082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G039082F01AtanIndex]
theorem q11EdgeS003G039082F01AtanRatio_exact : (q11EdgeS003G039082F01AtanReduced - (q11EdgeS003G039082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082F01AtanReduced * ((q11EdgeS003G039082F01AtanIndex : Rat) / 4)) = q11EdgeS003G039082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G039082F01AtanReduced = N3.frac (2830772015650000000000) (19944513572287017934741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G039082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G039082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G039082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19944513572287017934741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79778054289148071738964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2830772015650000000000 : Int) * 4 - (1 : Int) * 19944513572287017934741) * (79778054289148071738964 : Int) = (-8621425509687017934741 : Int) * 19944513572287017934741 * 4 := rfl
  have hBridge16 : (q11EdgeS003G039082F01AtanReduced - ((q11EdgeS003G039082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8621425509687017934741) (79778054289148071738964) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19944513572287017934741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19944513572287017934741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2830772015650000000000 : Int) * (1 : Int) * (19944513572287017934741 : Int) = (707693003912500000000 : Int) * 19944513572287017934741 * 4 := rfl
  have hBridge22 : (q11EdgeS003G039082F01AtanReduced * ((q11EdgeS003G039082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (707693003912500000000) (19944513572287017934741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19944513572287017934741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19944513572287017934741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 19944513572287017934741 + (707693003912500000000 : Int) * 1) * (19944513572287017934741 : Int) = (20652206576199517934741 : Int) * 1 * 19944513572287017934741 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082F01AtanReduced * ((q11EdgeS003G039082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20652206576199517934741) (19944513572287017934741) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79778054289148071738964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (19944513572287017934741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82608826304798071738964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20652206576199517934741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-8621425509687017934741 : Int) * 19944513572287017934741 * (82608826304798071738964 : Int) = (-8621425509687017934741 : Int) * 79778054289148071738964 * (20652206576199517934741 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082F01AtanReduced - ((q11EdgeS003G039082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082F01AtanReduced * ((q11EdgeS003G039082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8621425509687017934741) (82608826304798071738964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082F01AtanRatio = N3.frac (-8621425509687017934741) (82608826304798071738964) := rfl
  have hInt35 : (82608826304798071738964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (82608826304798071738964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-8621425509687017934741 : Int) * 82608826304798071738964 = (-8621425509687017934741 : Int) * 82608826304798071738964 := rfl
  have hBridge38 : ((q11EdgeS003G039082F01AtanReduced - ((q11EdgeS003G039082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082F01AtanReduced * ((q11EdgeS003G039082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082F01AtanDown_exact : rdn q11EdgeS003G039082F01AtanRatio = q11EdgeS003G039082F01AtanDown := by
  have hBridge1 : q11EdgeS003G039082F01AtanRatio = N3.frac (-8621425509687017934741) (82608826304798071738964) := rfl
  have hInt2 : 0 < (82608826304798071738964 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-114749936780 : Int) * 82608826304798071738964 ≤ (-8621425509687017934741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40076196989641011729904 rfl
  have hInt4 : (-8621425509687017934741 : Int) * 1099511627776 < ((-114749936780 : Int)+1) * 82608826304798071738964 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42532629315157060009059 rfl
  have hBridge5 : (rdn q11EdgeS003G039082F01AtanRatio) = N3.frac (-114749936780) 1099511627776 := root129_rdn_cert (-114749936780 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-114749936780 : Int) * 274877906944 = (-28687484195 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082F01AtanRatio) = q11EdgeS003G039082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082F01AtanUp_exact : rup q11EdgeS003G039082F01AtanRatio = q11EdgeS003G039082F01AtanUp := by
  have hBridge1 : q11EdgeS003G039082F01AtanRatio = N3.frac (-8621425509687017934741) (82608826304798071738964) := rfl
  have hInt2 : 0 < (82608826304798071738964 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-114749936779 : Int)-1) * 82608826304798071738964 < (-8621425509687017934741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40076196989641011729903 rfl
  have hInt4 : (-8621425509687017934741 : Int) * 1099511627776 ≤ (-114749936779 : Int) * 82608826304798071738964 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42532629315157060009060 rfl
  have hBridge5 : (rup q11EdgeS003G039082F01AtanRatio) = N3.frac (-114749936779) 1099511627776 := root129_rup_cert (-114749936779 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082F01AtanUp = N3.frac (-114749936779) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-114749936779 : Int) * 1099511627776 = (-114749936779 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082F01AtanRatio) = q11EdgeS003G039082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082F01AtanH0 : Rat := ((1700443513631722998121104656423769398759632797151589487458622509432143826348249925456929753339038541186351690431345193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS003G039082F01AtanH1 : Rat := ((7480062048076223903515046930478276219888320183274564019679891410223722464150166586903299939231 : Rat) / (693 * 2 ^ 304))
def q11EdgeS003G039082F01AtanH2 : Rat := ((296625737696070182858865394864177023208228650527988951857924574480387133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G039082F01AtanH3 : Rat := ((560444742087419317067891262602998627059492909679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G039082F01AtanH4 : Rat := ((823729755240112184428271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G039082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082F01AtanP1 : Rat := ((822971749438374798025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G039082F01AtanP2 : Rat := ((677282500373659149688484454993459543900625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G039082F01AtanP3 : Rat := ((557384364196507003256154673860161799030749668696570105046265625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G039082F01AtanP4 : Rat := ((458711585312395606237403105924136759662930735372312376430233532134737851639875390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G039082F01AtanP5 : Rat := ((377506675852192522008159923713638107174995890744923310803537827614184308573718821163667242526402353515625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G039082F01AtanP6 : Rat := ((310677329450744358101570406279061802174721330444944576898368844546920953271084387583409709886724246461290527530421758056640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G039082F01AtanH6_exact : hsum (-q11EdgeS003G039082F01AtanDown ^ 2) 6 0 = q11EdgeS003G039082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28687484195 : Int) * (-28687484195 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (822971749438374798025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01AtanDown ^ 2) = (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) := pow_two q11EdgeS003G039082F01AtanDown
  have hBridge8 : (q11EdgeS003G039082F01AtanDown ^ 2) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F01AtanDown ^ 2)) = N3.frac (-822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082F01AtanH5_exact : hsum (-q11EdgeS003G039082F01AtanDown ^ 2) 5 1 = q11EdgeS003G039082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28687484195 : Int) * (-28687484195 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (822971749438374798025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01AtanDown ^ 2) = (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) := pow_two q11EdgeS003G039082F01AtanDown
  have hBridge8 : (q11EdgeS003G039082F01AtanDown ^ 2) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F01AtanDown ^ 2)) = N3.frac (-822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-822971749438374798025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH6)) = q11EdgeS003G039082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F01AtanDown ^ 2) 5 0 q11EdgeS003G039082F01AtanH6 q11EdgeS003G039082F01AtanH5 q11EdgeS003G039082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aed3ba88ed45646a : q11EdgeS003G039082F01AtanH4 = N3.frac (823729755240112184428271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F01AtanH4_exact : hsum (-q11EdgeS003G039082F01AtanDown ^ 2) 4 2 = q11EdgeS003G039082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28687484195 : Int) * (-28687484195 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (822971749438374798025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01AtanDown ^ 2) = (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) := pow_two q11EdgeS003G039082F01AtanDown
  have hBridge8 : (q11EdgeS003G039082F01AtanDown ^ 2) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F01AtanDown ^ 2)) = N3.frac (-822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F01AtanH4 = N3.frac (823729755240112184428271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_aed3ba88ed45646a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-822971749438374798025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-822971749438374798025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH5) = N3.frac (-822971749438374798025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-822971749438374798025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823729755240112184428271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH5)) = N3.frac (823729755240112184428271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823729755240112184428271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823729755240112184428271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH5)) = q11EdgeS003G039082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F01AtanDown ^ 2) 4 1 q11EdgeS003G039082F01AtanH5 q11EdgeS003G039082F01AtanH4 q11EdgeS003G039082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7a5159bbc6731737 : q11EdgeS003G039082F01AtanH3 = N3.frac (560444742087419317067891262602998627059492909679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F01AtanH3_exact : hsum (-q11EdgeS003G039082F01AtanDown ^ 2) 3 3 = q11EdgeS003G039082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28687484195 : Int) * (-28687484195 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (822971749438374798025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01AtanDown ^ 2) = (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) := pow_two q11EdgeS003G039082F01AtanDown
  have hBridge8 : (q11EdgeS003G039082F01AtanDown ^ 2) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F01AtanDown ^ 2)) = N3.frac (-822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F01AtanH3 = N3.frac (560444742087419317067891262602998627059492909679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7a5159bbc6731737
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F01AtanH4 = N3.frac (823729755240112184428271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_aed3ba88ed45646a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-822971749438374798025 : Int) * (823729755240112184428271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-677906317734399404455711614143063849724964775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH4) = N3.frac (-677906317734399404455711614143063849724964775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-677906317734399404455711614143063849724964775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560444742087419317067891262602998627059492909679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH4)) = N3.frac (560444742087419317067891262602998627059492909679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560444742087419317067891262602998627059492909679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560444742087419317067891262602998627059492909679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH4)) = q11EdgeS003G039082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F01AtanDown ^ 2) 3 2 q11EdgeS003G039082F01AtanH4 q11EdgeS003G039082F01AtanH3 q11EdgeS003G039082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_54340983a0381099 : q11EdgeS003G039082F01AtanH2 = N3.frac (296625737696070182858865394864177023208228650527988951857924574480387133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F01AtanH2_exact : hsum (-q11EdgeS003G039082F01AtanDown ^ 2) 2 4 = q11EdgeS003G039082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28687484195 : Int) * (-28687484195 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (822971749438374798025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01AtanDown ^ 2) = (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) := pow_two q11EdgeS003G039082F01AtanDown
  have hBridge8 : (q11EdgeS003G039082F01AtanDown ^ 2) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F01AtanDown ^ 2)) = N3.frac (-822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F01AtanH2 = N3.frac (296625737696070182858865394864177023208228650527988951857924574480387133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_54340983a0381099
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F01AtanH3 = N3.frac (560444742087419317067891262602998627059492909679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7a5159bbc6731737
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-822971749438374798025 : Int) * (560444742087419317067891262602998627059492909679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-461230189859222236880493684139328340212001365828183162510451192583975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH3) = N3.frac (-461230189859222236880493684139328340212001365828183162510451192583975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-461230189859222236880493684139328340212001365828183162510451192583975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296625737696070182858865394864177023208228650527988951857924574480387133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH3)) = N3.frac (296625737696070182858865394864177023208228650527988951857924574480387133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296625737696070182858865394864177023208228650527988951857924574480387133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296625737696070182858865394864177023208228650527988951857924574480387133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH3)) = q11EdgeS003G039082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F01AtanDown ^ 2) 2 3 q11EdgeS003G039082F01AtanH3 q11EdgeS003G039082F01AtanH2 q11EdgeS003G039082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d7ea0872536e09ad : q11EdgeS003G039082F01AtanH1 = N3.frac (7480062048076223903515046930478276219888320183274564019679891410223722464150166586903299939231) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F01AtanH1_exact : hsum (-q11EdgeS003G039082F01AtanDown ^ 2) 1 5 = q11EdgeS003G039082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28687484195 : Int) * (-28687484195 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (822971749438374798025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01AtanDown ^ 2) = (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) := pow_two q11EdgeS003G039082F01AtanDown
  have hBridge8 : (q11EdgeS003G039082F01AtanDown ^ 2) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F01AtanDown ^ 2)) = N3.frac (-822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F01AtanH1 = N3.frac (7480062048076223903515046930478276219888320183274564019679891410223722464150166586903299939231) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d7ea0872536e09ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F01AtanH2 = N3.frac (296625737696070182858865394864177023208228650527988951857924574480387133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_54340983a0381099
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-822971749438374798025 : Int) * (296625737696070182858865394864177023208228650527988951857924574480387133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-48822920456036671333128333882785463357906999714736362671283690590070819775125879150536762465 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH2) = N3.frac (-48822920456036671333128333882785463357906999714736362671283690590070819775125879150536762465) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-48822920456036671333128333882785463357906999714736362671283690590070819775125879150536762465 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7480062048076223903515046930478276219888320183274564019679891410223722464150166586903299939231 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH2)) = N3.frac (7480062048076223903515046930478276219888320183274564019679891410223722464150166586903299939231) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7480062048076223903515046930478276219888320183274564019679891410223722464150166586903299939231 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7480062048076223903515046930478276219888320183274564019679891410223722464150166586903299939231 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH2)) = q11EdgeS003G039082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F01AtanDown ^ 2) 1 4 q11EdgeS003G039082F01AtanH2 q11EdgeS003G039082F01AtanH1 q11EdgeS003G039082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a3f4a8bfd88a64ac : q11EdgeS003G039082F01AtanH0 = N3.frac (1700443513631722998121104656423769398759632797151589487458622509432143826348249925456929753339038541186351690431345193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F01AtanH0_exact : hsum (-q11EdgeS003G039082F01AtanDown ^ 2) 0 6 = q11EdgeS003G039082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28687484195 : Int) * (-28687484195 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (822971749438374798025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F01AtanDown ^ 2) = (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) := pow_two q11EdgeS003G039082F01AtanDown
  have hBridge8 : (q11EdgeS003G039082F01AtanDown ^ 2) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F01AtanDown ^ 2)) = N3.frac (-822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F01AtanH0 = N3.frac (1700443513631722998121104656423769398759632797151589487458622509432143826348249925456929753339038541186351690431345193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a3f4a8bfd88a64ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F01AtanH1 = N3.frac (7480062048076223903515046930478276219888320183274564019679891410223722464150166586903299939231) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d7ea0872536e09ad
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-822971749438374798025 : Int) * (7480062048076223903515046930478276219888320183274564019679891410223722464150166586903299939231 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-6155879749612882760731267913700874172883410000445171346887948639248997879723009149950653825664367506085384398818775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH1) = N3.frac (-6155879749612882760731267913700874172883410000445171346887948639248997879723009149950653825664367506085384398818775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-6155879749612882760731267913700874172883410000445171346887948639248997879723009149950653825664367506085384398818775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1700443513631722998121104656423769398759632797151589487458622509432143826348249925456929753339038541186351690431345193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH1)) = N3.frac (1700443513631722998121104656423769398759632797151589487458622509432143826348249925456929753339038541186351690431345193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1700443513631722998121104656423769398759632797151589487458622509432143826348249925456929753339038541186351690431345193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1700443513631722998121104656423769398759632797151589487458622509432143826348249925456929753339038541186351690431345193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082F01AtanDown ^ 2)) * q11EdgeS003G039082F01AtanH1)) = q11EdgeS003G039082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F01AtanDown ^ 2) 0 5 q11EdgeS003G039082F01AtanH1 q11EdgeS003G039082F01AtanH0 q11EdgeS003G039082F01AtanH1_exact hBridge33
theorem q11EdgeS003G039082F01AtanP0_exact : (q11EdgeS003G039082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G039082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_653ca06929c4405d : q11EdgeS003G039082F01AtanP1 = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F01AtanP1_exact : (q11EdgeS003G039082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G039082F01AtanP1 = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_653ca06929c4405d
  have hBridge2 : q11EdgeS003G039082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28687484195 : Int) * (-28687484195 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (822971749438374798025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F01AtanDown ^ 2) = (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) := pow_two q11EdgeS003G039082F01AtanDown
  have hBridge10 : (q11EdgeS003G039082F01AtanDown ^ 2) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (822971749438374798025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (822971749438374798025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F01AtanP0 * (q11EdgeS003G039082F01AtanDown ^ 2)) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (822971749438374798025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (822971749438374798025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F01AtanP0 * (q11EdgeS003G039082F01AtanDown ^ 2)) = q11EdgeS003G039082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F01AtanDown ^ 2) 0 q11EdgeS003G039082F01AtanP0 q11EdgeS003G039082F01AtanP1 q11EdgeS003G039082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_03f2d672c6d23cae : q11EdgeS003G039082F01AtanP2 = N3.frac (677282500373659149688484454993459543900625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F01AtanP2_exact : (q11EdgeS003G039082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G039082F01AtanP2 = N3.frac (677282500373659149688484454993459543900625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_03f2d672c6d23cae
  have hBridge2 : q11EdgeS003G039082F01AtanP1 = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_653ca06929c4405d
  have hBridge3 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28687484195 : Int) * (-28687484195 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (822971749438374798025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F01AtanDown ^ 2) = (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) := pow_two q11EdgeS003G039082F01AtanDown
  have hBridge10 : (q11EdgeS003G039082F01AtanDown ^ 2) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (822971749438374798025 : Int) * (822971749438374798025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (677282500373659149688484454993459543900625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F01AtanP1 * (q11EdgeS003G039082F01AtanDown ^ 2)) = N3.frac (677282500373659149688484454993459543900625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (677282500373659149688484454993459543900625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (677282500373659149688484454993459543900625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F01AtanP1 * (q11EdgeS003G039082F01AtanDown ^ 2)) = q11EdgeS003G039082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F01AtanDown ^ 2) 1 q11EdgeS003G039082F01AtanP1 q11EdgeS003G039082F01AtanP2 q11EdgeS003G039082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_56c7230754435481 : q11EdgeS003G039082F01AtanP3 = N3.frac (557384364196507003256154673860161799030749668696570105046265625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F01AtanP3_exact : (q11EdgeS003G039082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G039082F01AtanP3 = N3.frac (557384364196507003256154673860161799030749668696570105046265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_56c7230754435481
  have hBridge2 : q11EdgeS003G039082F01AtanP2 = N3.frac (677282500373659149688484454993459543900625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_03f2d672c6d23cae
  have hBridge3 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28687484195 : Int) * (-28687484195 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (822971749438374798025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F01AtanDown ^ 2) = (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) := pow_two q11EdgeS003G039082F01AtanDown
  have hBridge10 : (q11EdgeS003G039082F01AtanDown ^ 2) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (677282500373659149688484454993459543900625 : Int) * (822971749438374798025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (557384364196507003256154673860161799030749668696570105046265625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F01AtanP2 * (q11EdgeS003G039082F01AtanDown ^ 2)) = N3.frac (557384364196507003256154673860161799030749668696570105046265625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (557384364196507003256154673860161799030749668696570105046265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (557384364196507003256154673860161799030749668696570105046265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F01AtanP2 * (q11EdgeS003G039082F01AtanDown ^ 2)) = q11EdgeS003G039082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F01AtanDown ^ 2) 2 q11EdgeS003G039082F01AtanP2 q11EdgeS003G039082F01AtanP3 q11EdgeS003G039082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4713966c3e0b85be : q11EdgeS003G039082F01AtanP4 = N3.frac (458711585312395606237403105924136759662930735372312376430233532134737851639875390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F01AtanP4_exact : (q11EdgeS003G039082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G039082F01AtanP4 = N3.frac (458711585312395606237403105924136759662930735372312376430233532134737851639875390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4713966c3e0b85be
  have hBridge2 : q11EdgeS003G039082F01AtanP3 = N3.frac (557384364196507003256154673860161799030749668696570105046265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_56c7230754435481
  have hBridge3 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28687484195 : Int) * (-28687484195 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (822971749438374798025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F01AtanDown ^ 2) = (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) := pow_two q11EdgeS003G039082F01AtanDown
  have hBridge10 : (q11EdgeS003G039082F01AtanDown ^ 2) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (557384364196507003256154673860161799030749668696570105046265625 : Int) * (822971749438374798025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (458711585312395606237403105924136759662930735372312376430233532134737851639875390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F01AtanP3 * (q11EdgeS003G039082F01AtanDown ^ 2)) = N3.frac (458711585312395606237403105924136759662930735372312376430233532134737851639875390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (458711585312395606237403105924136759662930735372312376430233532134737851639875390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (458711585312395606237403105924136759662930735372312376430233532134737851639875390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F01AtanP3 * (q11EdgeS003G039082F01AtanDown ^ 2)) = q11EdgeS003G039082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F01AtanDown ^ 2) 3 q11EdgeS003G039082F01AtanP3 q11EdgeS003G039082F01AtanP4 q11EdgeS003G039082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_44d7781da28acc8b : q11EdgeS003G039082F01AtanP5 = N3.frac (377506675852192522008159923713638107174995890744923310803537827614184308573718821163667242526402353515625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F01AtanP5_exact : (q11EdgeS003G039082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G039082F01AtanP5 = N3.frac (377506675852192522008159923713638107174995890744923310803537827614184308573718821163667242526402353515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_44d7781da28acc8b
  have hBridge2 : q11EdgeS003G039082F01AtanP4 = N3.frac (458711585312395606237403105924136759662930735372312376430233532134737851639875390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4713966c3e0b85be
  have hBridge3 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28687484195 : Int) * (-28687484195 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (822971749438374798025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F01AtanDown ^ 2) = (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) := pow_two q11EdgeS003G039082F01AtanDown
  have hBridge10 : (q11EdgeS003G039082F01AtanDown ^ 2) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (458711585312395606237403105924136759662930735372312376430233532134737851639875390625 : Int) * (822971749438374798025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (377506675852192522008159923713638107174995890744923310803537827614184308573718821163667242526402353515625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F01AtanP4 * (q11EdgeS003G039082F01AtanDown ^ 2)) = N3.frac (377506675852192522008159923713638107174995890744923310803537827614184308573718821163667242526402353515625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (377506675852192522008159923713638107174995890744923310803537827614184308573718821163667242526402353515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (377506675852192522008159923713638107174995890744923310803537827614184308573718821163667242526402353515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F01AtanP4 * (q11EdgeS003G039082F01AtanDown ^ 2)) = q11EdgeS003G039082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F01AtanDown ^ 2) 4 q11EdgeS003G039082F01AtanP4 q11EdgeS003G039082F01AtanP5 q11EdgeS003G039082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1ff52c440d66fc5a : q11EdgeS003G039082F01AtanP6 = N3.frac (310677329450744358101570406279061802174721330444944576898368844546920953271084387583409709886724246461290527530421758056640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F01AtanP6_exact : (q11EdgeS003G039082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G039082F01AtanP6 = N3.frac (310677329450744358101570406279061802174721330444944576898368844546920953271084387583409709886724246461290527530421758056640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1ff52c440d66fc5a
  have hBridge2 : q11EdgeS003G039082F01AtanP5 = N3.frac (377506675852192522008159923713638107174995890744923310803537827614184308573718821163667242526402353515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_44d7781da28acc8b
  have hBridge3 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28687484195 : Int) * (-28687484195 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (822971749438374798025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F01AtanDown ^ 2) = (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanDown) := pow_two q11EdgeS003G039082F01AtanDown
  have hBridge10 : (q11EdgeS003G039082F01AtanDown ^ 2) = N3.frac (822971749438374798025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (377506675852192522008159923713638107174995890744923310803537827614184308573718821163667242526402353515625 : Int) * (822971749438374798025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (310677329450744358101570406279061802174721330444944576898368844546920953271084387583409709886724246461290527530421758056640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F01AtanP5 * (q11EdgeS003G039082F01AtanDown ^ 2)) = N3.frac (310677329450744358101570406279061802174721330444944576898368844546920953271084387583409709886724246461290527530421758056640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310677329450744358101570406279061802174721330444944576898368844546920953271084387583409709886724246461290527530421758056640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (310677329450744358101570406279061802174721330444944576898368844546920953271084387583409709886724246461290527530421758056640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F01AtanP5 * (q11EdgeS003G039082F01AtanDown ^ 2)) = q11EdgeS003G039082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F01AtanDown ^ 2) 5 q11EdgeS003G039082F01AtanP5 q11EdgeS003G039082F01AtanP6 q11EdgeS003G039082F01AtanP5_exact hBridge19
def q11EdgeS003G039082F01AtanSeries : QI := ⟨((-47915684454194110012974587710096727192663242387721255202447613166129640421405620994292937760672120045325815422247776933402557154366545276753439019359055 : Rat) / (9009 * 2 ^ 494)), ((-47915684453762679453019112702560982698174961189827658750041165222468531763490825509508597545882234010138409757904910084175567215977955117588366258742449 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS003G039082F01AtanShifted : QI := ⟨((30978106616113907914795555811950219218986130863786434202455024926630598714363555882031411524583369376430409054513341451281884677739919434746250871176012312904049027941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((30978106616319630037406142339352622662003342782487888115299177114782039450146662379680916607028008376592002633578184654812136898456098951255491239243534265086363374747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G039082F01AtanPositive : QI := ⟨((314153245606547634262775851917999110440339632564731915186508797561597777591380097075055285568885554271207799580297065780215778571245967461418455558285551373190644558693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((314153245606753356386485025659846700368220782352308628288747056025814402901307349863691703698010945946043761818834526138753018324089988863305238536231772862963754538139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G039082F01AtanValue : QI := ⟨((786043979727 : Rat) / 549755813888), ((49127748733 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_19032b9bd019315b : q11EdgeS003G039082F01AtanSeries.lo = N3.frac (-47915684454194110012974587710096727192663242387721255202447613166129640421405620994292937760672120045325815422247776933402557154366545276753439019359055) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_333d5f55597462ac : q11EdgeS003G039082F01AtanSeries.hi = N3.frac (-47915684453762679453019112702560982698174961189827658750041165222468531763490825509508597545882234010138409757904910084175567215977955117588366258742449) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F01AtanSeries_exact : atser q11EdgeS003G039082F01AtanRatio = q11EdgeS003G039082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082F01AtanRatio q11EdgeS003G039082F01AtanDown q11EdgeS003G039082F01AtanUp q11EdgeS003G039082F01AtanH0 q11EdgeS003G039082F01AtanP6 q11EdgeS003G039082F01AtanSeries
    q11EdgeS003G039082F01AtanDown_exact q11EdgeS003G039082F01AtanUp_exact q11EdgeS003G039082F01AtanH0_exact q11EdgeS003G039082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F01AtanDown = N3.frac (-28687484195) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G039082F01AtanUp = N3.frac (-114749936779) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082F01AtanH0 = N3.frac (1700443513631722998121104656423769398759632797151589487458622509432143826348249925456929753339038541186351690431345193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a3f4a8bfd88a64ac
  have hBridge7 : q11EdgeS003G039082F01AtanP6 = N3.frac (310677329450744358101570406279061802174721330444944576898368844546920953271084387583409709886724246461290527530421758056640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1ff52c440d66fc5a
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-28687484195 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28687484194 rfl
  have hBridge11 : q11EdgeS003G039082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-28687484195 : Int) * (1700443513631722998121104656423769398759632797151589487458622509432143826348249925456929753339038541186351690431345193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (-48781446421800320559217204527097789849241618472289864440597383955805864443332244302455600452138916626779320668960747956776724635 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanH0) = N3.frac (-48781446421800320559217204527097789849241618472289864440597383955805864443332244302455600452138916626779320668960747956776724635) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G039082F01AtanDown) = N3.frac (28687484195) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-28687484195) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (28687484195 : Int) * (310677329450744358101570406279061802174721330444944576898368844546920953271084387583409709886724246461290527530421758056640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8912550978363036804024221234810314209315534795668719867422918349220206782878566919310320296584937060681556687832186565933991844482421875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G039082F01AtanDown) * q11EdgeS003G039082F01AtanP6) = N3.frac (8912550978363036804024221234810314209315534795668719867422918349220206782878566919310320296584937060681556687832186565933991844482421875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8912550978363036804024221234810314209315534795668719867422918349220206782878566919310320296584937060681556687832186565933991844482421875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (8912550978363036804024221234810314209315534795668719867422918349220206782878566919310320296584937060681556687832186565933991844482421875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G039082F01AtanDown) * q11EdgeS003G039082F01AtanP6) / (13 : Rat)) = N3.frac (8912550978363036804024221234810314209315534795668719867422918349220206782878566919310320296584937060681556687832186565933991844482421875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-48781446421800320559217204527097789849241618472289864440597383955805864443332244302455600452138916626779320668960747956776724635 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (8912550978363036804024221234810314209315534795668719867422918349220206782878566919310320296584937060681556687832186565933991844482421875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-47915684454194110012974587710096727192663242387721255202447613166129640421405620994292937760672120045325815422247776933402557154366545276753439019359055 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanH0) - (((-q11EdgeS003G039082F01AtanDown) * q11EdgeS003G039082F01AtanP6) / (13 : Rat))) = N3.frac (-47915684454194110012974587710096727192663242387721255202447613166129640421405620994292937760672120045325815422247776933402557154366545276753439019359055) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-48781446421800320559217204527097789849241618472289864440597383955805864443332244302455600452138916626779320668960747956776724635 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (8912550978363036804024221234810314209315534795668719867422918349220206782878566919310320296584937060681556687832186565933991844482421875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-47915684454181757217318576541086349622031795292227143871220816320393392256573601787691868066921955941394748699481672295833221743786160764056986382640305 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanH0) + (((-q11EdgeS003G039082F01AtanDown) * q11EdgeS003G039082F01AtanP6) / (13 : Rat))) = N3.frac (-47915684454181757217318576541086349622031795292227143871220816320393392256573601787691868066921955941394748699481672295833221743786160764056986382640305) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-114749936779 : Int) * 274877906944 - (-28687484195 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G039082F01AtanUp - q11EdgeS003G039082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-47915684454181757217318576541086349622031795292227143871220816320393392256573601787691868066921955941394748699481672295833221743786160764056986382640305 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-47915684453762679453019112702560982698174961189827658750041165222468531763490825509508597545882234010138409757904910084175567215977955117588366258742449 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanH0) + (((-q11EdgeS003G039082F01AtanDown) * q11EdgeS003G039082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G039082F01AtanUp - q11EdgeS003G039082F01AtanDown)) = N3.frac (-47915684453762679453019112702560982698174961189827658750041165222468531763490825509508597545882234010138409757904910084175567215977955117588366258742449) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G039082F01AtanSeries.lo = N3.frac (-47915684454194110012974587710096727192663242387721255202447613166129640421405620994292937760672120045325815422247776933402557154366545276753439019359055) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19032b9bd019315b
  have hBridge53 : q11EdgeS003G039082F01AtanSeries.hi = N3.frac (-47915684453762679453019112702560982698174961189827658750041165222468531763490825509508597545882234010138409757904910084175567215977955117588366258742449) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_333d5f55597462ac
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-47915684454194110012974587710096727192663242387721255202447613166129640421405620994292937760672120045325815422247776933402557154366545276753439019359055 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-47915684454194110012974587710096727192663242387721255202447613166129640421405620994292937760672120045325815422247776933402557154366545276753439019359055 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanH0) - (((-q11EdgeS003G039082F01AtanDown) * q11EdgeS003G039082F01AtanP6) / (13 : Rat))) = q11EdgeS003G039082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-47915684453762679453019112702560982698174961189827658750041165222468531763490825509508597545882234010138409757904910084175567215977955117588366258742449 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-47915684453762679453019112702560982698174961189827658750041165222468531763490825509508597545882234010138409757904910084175567215977955117588366258742449 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G039082F01AtanDown * q11EdgeS003G039082F01AtanH0) + (((-q11EdgeS003G039082F01AtanDown) * q11EdgeS003G039082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G039082F01AtanUp - q11EdgeS003G039082F01AtanDown)) = q11EdgeS003G039082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_49b06b2ef1a660ff : q11EdgeS003G039082F01AtanShifted.lo = N3.frac (30978106616113907914795555811950219218986130863786434202455024926630598714363555882031411524583369376430409054513341451281884677739919434746250871176012312904049027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_850a2c22f052c1ba : q11EdgeS003G039082F01AtanShifted.hi = N3.frac (30978106616319630037406142339352622662003342782487888115299177114782039450146662379680916607028008376592002633578184654812136898456098951255491239243534265086363374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F01AtanShifted_exact : atanS q11EdgeS003G039082F01AtanReduced = q11EdgeS003G039082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082F01AtanReduced q11EdgeS003G039082F01AtanRatio q11EdgeS003G039082F01AtanIndex q11EdgeS003G039082F01AtanSeries q11EdgeS003G039082F01AtanShifted
    q11EdgeS003G039082F01AtanIndex_exact q11EdgeS003G039082F01AtanRatio_exact q11EdgeS003G039082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G039082F01AtanSeries.lo = N3.frac (-47915684454194110012974587710096727192663242387721255202447613166129640421405620994292937760672120045325815422247776933402557154366545276753439019359055) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19032b9bd019315b
  have hBridge9 : q11EdgeS003G039082F01AtanSeries.hi = N3.frac (-47915684453762679453019112702560982698174961189827658750041165222468531763490825509508597545882234010138409757904910084175567215977955117588366258742449) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_333d5f55597462ac
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-47915684454194110012974587710096727192663242387721255202447613166129640421405620994292937760672120045325815422247776933402557154366545276753439019359055 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (30978106616113907914795555811950219218986130863786434202455024926630598714363555882031411524583369376430409054513341451281884677739919434746250871176012312904049027941 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G039082F01AtanSeries.lo) = N3.frac (30978106616113907914795555811950219218986130863786434202455024926630598714363555882031411524583369376430409054513341451281884677739919434746250871176012312904049027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-47915684453762679453019112702560982698174961189827658750041165222468531763490825509508597545882234010138409757904910084175567215977955117588366258742449 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (30978106616319630037406142339352622662003342782487888115299177114782039450146662379680916607028008376592002633578184654812136898456098951255491239243534265086363374747 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G039082F01AtanSeries.hi) = N3.frac (30978106616319630037406142339352622662003342782487888115299177114782039450146662379680916607028008376592002633578184654812136898456098951255491239243534265086363374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G039082F01AtanShifted.lo = N3.frac (30978106616113907914795555811950219218986130863786434202455024926630598714363555882031411524583369376430409054513341451281884677739919434746250871176012312904049027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_49b06b2ef1a660ff
  have hBridge21 : q11EdgeS003G039082F01AtanShifted.hi = N3.frac (30978106616319630037406142339352622662003342782487888115299177114782039450146662379680916607028008376592002633578184654812136898456098951255491239243534265086363374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_850a2c22f052c1ba
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (30978106616113907914795555811950219218986130863786434202455024926630598714363555882031411524583369376430409054513341451281884677739919434746250871176012312904049027941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (30978106616113907914795555811950219218986130863786434202455024926630598714363555882031411524583369376430409054513341451281884677739919434746250871176012312904049027941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G039082F01AtanSeries.lo) = q11EdgeS003G039082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (30978106616319630037406142339352622662003342782487888115299177114782039450146662379680916607028008376592002633578184654812136898456098951255491239243534265086363374747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (30978106616319630037406142339352622662003342782487888115299177114782039450146662379680916607028008376592002633578184654812136898456098951255491239243534265086363374747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G039082F01AtanSeries.hi) = q11EdgeS003G039082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G039082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6725b575f1362b64 : q11EdgeS003G039082F01AtanPositive.lo = N3.frac (314153245606547634262775851917999110440339632564731915186508797561597777591380097075055285568885554271207799580297065780215778571245967461418455558285551373190644558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5efe5b8cd2c12d5e : q11EdgeS003G039082F01AtanPositive.hi = N3.frac (314153245606753356386485025659846700368220782352308628288747056025814402901307349863691703698010945946043761818834526138753018324089988863305238536231772862963754538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G039082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F01AtanPositive_exact : atanP q11EdgeS003G039082F01AtanMagnitude = q11EdgeS003G039082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082F01AtanMagnitude q11EdgeS003G039082F01AtanReduced q11EdgeS003G039082F01AtanShifted q11EdgeS003G039082F01AtanPositive
    q11EdgeS003G039082F01AtanReduced_exact q11EdgeS003G039082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F01AtanMagnitude = N3.frac (19944513572287017934741) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (1 : Int) * 2830772015650000000000 < (19944513572287017934741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17113741556637017934740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082F01AtanShifted.lo = N3.frac (30978106616113907914795555811950219218986130863786434202455024926630598714363555882031411524583369376430409054513341451281884677739919434746250871176012312904049027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_49b06b2ef1a660ff
  have hBridge24 : q11EdgeS003G039082F01AtanShifted.hi = N3.frac (30978106616319630037406142339352622662003342782487888115299177114782039450146662379680916607028008376592002633578184654812136898456098951255491239243534265086363374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_850a2c22f052c1ba
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (30978106616319630037406142339352622662003342782487888115299177114782039450146662379680916607028008376592002633578184654812136898456098951255491239243534265086363374747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (314153245606547634262775851917999110440339632564731915186508797561597777591380097075055285568885554271207799580297065780215778571245967461418455558285551373190644558693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082F01AtanShifted.hi) = N3.frac (314153245606547634262775851917999110440339632564731915186508797561597777591380097075055285568885554271207799580297065780215778571245967461418455558285551373190644558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (30978106616113907914795555811950219218986130863786434202455024926630598714363555882031411524583369376430409054513341451281884677739919434746250871176012312904049027941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (314153245606753356386485025659846700368220782352308628288747056025814402901307349863691703698010945946043761818834526138753018324089988863305238536231772862963754538139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082F01AtanShifted.lo) = N3.frac (314153245606753356386485025659846700368220782352308628288747056025814402901307349863691703698010945946043761818834526138753018324089988863305238536231772862963754538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082F01AtanPositive.lo = N3.frac (314153245606547634262775851917999110440339632564731915186508797561597777591380097075055285568885554271207799580297065780215778571245967461418455558285551373190644558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6725b575f1362b64
  have hBridge46 : q11EdgeS003G039082F01AtanPositive.hi = N3.frac (314153245606753356386485025659846700368220782352308628288747056025814402901307349863691703698010945946043761818834526138753018324089988863305238536231772862963754538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5efe5b8cd2c12d5e
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (314153245606547634262775851917999110440339632564731915186508797561597777591380097075055285568885554271207799580297065780215778571245967461418455558285551373190644558693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (314153245606547634262775851917999110440339632564731915186508797561597777591380097075055285568885554271207799580297065780215778571245967461418455558285551373190644558693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082F01AtanShifted.hi) = q11EdgeS003G039082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (314153245606753356386485025659846700368220782352308628288747056025814402901307349863691703698010945946043761818834526138753018324089988863305238536231772862963754538139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (314153245606753356386485025659846700368220782352308628288747056025814402901307349863691703698010945946043761818834526138753018324089988863305238536231772862963754538139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082F01AtanShifted.lo) = q11EdgeS003G039082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082F01AtanValue_exact : atanI q11EdgeS003G039082F01AtanArgument = q11EdgeS003G039082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082F01AtanArgument q11EdgeS003G039082F01AtanMagnitude q11EdgeS003G039082F01AtanPositive q11EdgeS003G039082F01AtanValue
    q11EdgeS003G039082F01AtanMagnitude_exact q11EdgeS003G039082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F01AtanArgument = N3.frac (19944513572287017934741) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (0 : Int) * 2830772015650000000000 ≤ (19944513572287017934741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19944513572287017934741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082F01AtanPositive.lo = N3.frac (314153245606547634262775851917999110440339632564731915186508797561597777591380097075055285568885554271207799580297065780215778571245967461418455558285551373190644558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6725b575f1362b64
  have hBridge10 : q11EdgeS003G039082F01AtanPositive.hi = N3.frac (314153245606753356386485025659846700368220782352308628288747056025814402901307349863691703698010945946043761818834526138753018324089988863305238536231772862963754538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5efe5b8cd2c12d5e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1572087959454 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (314153245606547634262775851917999110440339632564731915186508797561597777591380097075055285568885554271207799580297065780215778571245967461418455558285551373190644558693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 91283047497158444355606169189294704867962264146480430201103391907403100186747523830659754209707387183953164854973761161365569922681874907941638446517645503177601056768 rfl
  have hInt13 : (314153245606547634262775851917999110440339632564731915186508797561597777591380097075055285568885554271207799580297065780215778571245967461418455558285551373190644558693 : Int) * 1099511627776 < ((1572087959454 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 128434395391878852617181404585757133010858991066556484627725866289979509149403011104213977684816043817444341570594615914142952053058032610217488081482354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G039082F01AtanPositive.lo) = N3.frac (1572087959454) 1099511627776 := root129_rdn_cert (1572087959454 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1572087959456 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (314153245606753356386485025659846700368220782352308628288747056025814402901307349863691703698010945946043761818834526138753018324089988863305238536231772862963754538139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 97759471717130411105659006721388316594089454447177788346505676909614696628060361484601977927631694860147494797758443049362944965260197131481211527581535917718963748863 rfl
  have hInt17 : (314153245606753356386485025659846700368220782352308628288747056025814402901307349863691703698010945946043761818834526138753018324089988863305238536231772862963754538139 : Int) * 1099511627776 ≤ (1572087959456 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 121957971171906885867128567053663521284731800765859126482323581287767912708090173450271753966891736141250011627809934026145577010479710386677915000418464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G039082F01AtanPositive.hi) = N3.frac (1572087959456) 1099511627776 := root129_rup_cert (1572087959456 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082F01AtanValue.lo = N3.frac (786043979727) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G039082F01AtanValue.hi = N3.frac (49127748733) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1572087959454 : Int) * 549755813888 = (786043979727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082F01AtanPositive.lo) = q11EdgeS003G039082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1572087959456 : Int) * 34359738368 = (49127748733 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082F01AtanPositive.hi) = q11EdgeS003G039082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082F01 : EV := ⟨⟨((1109968737895 : Rat) / 549755813888), ((554984368949 : Rat) / 274877906944)⟩, ⟨((2933852090237 : Rat) / 2199023255552), ((2933852090239 : Rat) / 2199023255552)⟩, ⟨((786043979727 : Rat) / 549755813888), ((49127748733 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G039082F01AtU_exact : edge q11EdgeS003G039082F01U q11EdgeS003G039082Y = q11EdgeS003G039082F01 := by
  refine q11Edge082_exact q11EdgeS003G039082F01U q11EdgeS003G039082Y q11EdgeS003G039082F01LogArgument q11EdgeS003G039082F01AtanArgument q11EdgeS003G039082F01LogValue q11EdgeS003G039082F01AtanValue q11EdgeS003G039082F01
    q11EdgeS003G039082F01LogArgument_exact q11EdgeS003G039082F01AtanArgument_exact q11EdgeS003G039082F01LogValue_exact q11EdgeS003G039082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F01U = N3.frac (19944513572287017934741) (5305610884788130045000) := rfl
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
  have hInt18 : (0 : Int) * 5305610884788130045000 ≤ (19944513572287017934741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19944513572287017934741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082F01LogValue.lo = N3.frac (2933852090237) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G039082F01LogValue.hi = N3.frac (2933852090239) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2933852090237 : Int) * (2199023255552 : Int) = (2933852090237 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F01LogValue.lo) = N3.frac (2933852090237) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2933852090239 : Int) * (2199023255552 : Int) = (2933852090239 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F01LogValue.hi) = N3.frac (2933852090239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082F01AtanValue.lo = N3.frac (786043979727) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G039082F01AtanValue.hi = N3.frac (49127748733) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2933852090237 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (734828834685 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F01LogValue.lo) - (1 : Rat)) = N3.frac (734828834685) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2333432344111784185064448851968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19944513572287017934741 : Int) * (734828834685 : Int) * (2333432344111784185064448851968000 : Int) = (2931160733336567179867884881458317 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F01LogValue.lo) - (1 : Rat))) = N3.frac (2931160733336567179867884881458317) (2333432344111784185064448851968000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (786043979727 : Int) * (4557485047093328486454001664 : Int) = (3476736407627105510511796875 : Int) * 1061122176957626009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082F01AtanValue.lo) = N3.frac (3476736407627105510511796875) (4557485047093328486454001664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2333432344111784185064448851968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2333432344111784185064448851968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2931160733336567179867884881458317 : Int) * 4557485047093328486454001664 + (3476736407627105510511796875 : Int) * 2333432344111784185064448851968000) * (2333432344111784185064448851968000 : Int) = (4711249774041645201249924881458317 : Int) * 2333432344111784185064448851968000 * 4557485047093328486454001664 := rfl
  have hBridge57 : ((q11EdgeS003G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F01AtanValue.lo)) = N3.frac (4711249774041645201249924881458317) (2333432344111784185064448851968000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2933852090239 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (734828834687 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F01LogValue.hi) - (1 : Rat)) = N3.frac (734828834687) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19944513572287017934741 : Int) * (734828834687 : Int) * (11667161720558920925322244259840000 : Int) = (14655803666722724926483998443161067 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F01LogValue.hi) - (1 : Rat))) = N3.frac (14655803666722724926483998443161067) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (284842815443333030403375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (49127748733 : Int) * (284842815443333030403375104 : Int) = (217296025476970536986640625 : Int) * 1061122176957626009 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082F01AtanValue.hi) = N3.frac (217296025476970536986640625) (284842815443333030403375104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (284842815443333030403375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14655803666722724926483998443161067 : Int) * 284842815443333030403375104 + (217296025476970536986640625 : Int) * 11667161720558920925322244259840000) * (11667161720558920925322244259840000 : Int) = (23556248870259438121456798443161067 : Int) * 11667161720558920925322244259840000 * 284842815443333030403375104 := rfl
  have hBridge77 : ((q11EdgeS003G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F01AtanValue.hi)) = N3.frac (23556248870259438121456798443161067) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2333432344111784185064448851968000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2219937475790 : Int) * 2333432344111784185064448851968000 ≤ (4711249774041645201249924881458317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1584652254149213304552671508692992 rfl
  have hInt80 : (4711249774041645201249924881458317 : Int) * 1099511627776 < ((2219937475790 : Int)+1) * 2333432344111784185064448851968000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748780089962570880511777343275007 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F01AtanValue.lo))) = N3.frac (2219937475790) 1099511627776 := root129_rdn_cert (2219937475790 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11667161720558920925322244259840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2219937475796 : Int)-1) * 11667161720558920925322244259840000 < (23556248870259438121456798443161067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5895768821243429547929701546196991 rfl
  have hInt84 : (23556248870259438121456798443161067 : Int) * 1099511627776 ≤ (2219937475796 : Int) * 11667161720558920925322244259840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5771392899315491377392542713643008 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F01AtanValue.hi))) = N3.frac (2219937475796) 1099511627776 := root129_rup_cert (2219937475796 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082F01.g.lo = N3.frac (1109968737895) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2219937475790 : Int) * 549755813888 = (1109968737895 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F01AtanValue.lo))) = q11EdgeS003G039082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082F01.g.hi = N3.frac (554984368949) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2219937475796 : Int) * 274877906944 = (554984368949 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F01AtanValue.hi))) = q11EdgeS003G039082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082F01.l.lo = N3.frac (2933852090237) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2933852090237 : Int) * 2199023255552 = (2933852090237 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F01LogValue.lo) = q11EdgeS003G039082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082F01.l.hi = N3.frac (2933852090239) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2933852090239 : Int) * 2199023255552 = (2933852090239 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F01LogValue.hi) = q11EdgeS003G039082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082F01.a.lo = N3.frac (786043979727) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (786043979727 : Int) * 549755813888 = (786043979727 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G039082F01AtanValue.lo = q11EdgeS003G039082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082F01.a.hi = N3.frac (49127748733) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (49127748733 : Int) * 34359738368 = (49127748733 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G039082F01AtanValue.hi = q11EdgeS003G039082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082F01_exact : edge (q11EdgeS003G039082X + frequencyEdge 1) q11EdgeS003G039082Y = q11EdgeS003G039082F01 := by
  rw [q11EdgeS003G039082F01U_exact]
  exact q11EdgeS003G039082F01AtU_exact

end Li2Lean.P0.Q11Data
end
