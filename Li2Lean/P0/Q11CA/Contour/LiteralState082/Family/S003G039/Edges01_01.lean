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
def q11EdgeS003G039082P01U : Rat := ((4998246581654637050183 : Rat) / 2652805442394065022500)
def q11EdgeS003G039082P01LogArgument : Rat := ((26985786442169055318405385016118299660333489 : Rat) / 7037376715195571036534992131957925506250000)
def q11EdgeS003G039082P01AtanArgument : Rat := ((4998246581654637050183 : Rat) / 1415386007825000000000)
theorem q11EdgeS003G039082P01U_exact : q11EdgeS003G039082X - pinnedEdge 1 = q11EdgeS003G039082P01U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 32 - (12 : Int) * 5305610884788130045000) * (2652805442394065022500 : Int) = (4998246581654637050183 : Int) * 5305610884788130045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G039082X - pinnedEdge 1) = N3.frac (4998246581654637050183) (2652805442394065022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082P01U = N3.frac (4998246581654637050183) (2652805442394065022500) := rfl
  have hInt9 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4998246581654637050183 : Int) * 2652805442394065022500 = (4998246581654637050183 : Int) * 2652805442394065022500 := rfl
  have hBridge12 : (q11EdgeS003G039082X - pinnedEdge 1) = q11EdgeS003G039082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082P01LogArgument_exact : q11EdgeS003G039082P01U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082P01LogArgument := by
  have hBridge1 : q11EdgeS003G039082P01U = N3.frac (4998246581654637050183) (2652805442394065022500) := rfl
  have hInt2 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4998246581654637050183 : Int) * (4998246581654637050183 : Int) * (7037376715195571036534992131957925506250000 : Int) = (24982468891022264357174760016118299660333489 : Int) * 2652805442394065022500 * 2652805442394065022500 := rfl
  have hBridge6 : (q11EdgeS003G039082P01U * q11EdgeS003G039082P01U) = N3.frac (24982468891022264357174760016118299660333489) (7037376715195571036534992131957925506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01U ^ 2) = (q11EdgeS003G039082P01U * q11EdgeS003G039082P01U) := pow_two q11EdgeS003G039082P01U
  have hBridge8 : (q11EdgeS003G039082P01U ^ 2) = N3.frac (24982468891022264357174760016118299660333489) (7037376715195571036534992131957925506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt10 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1125980274431291365845598741113268081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (566154403130000000 : Int) * (566154403130000000 : Int) * (1125980274431291365845598741113268081 : Int) = (320530808183486553796900000000000000 : Int) * 1061122176957626009 * 1061122176957626009 := rfl
  have hBridge14 : (q11EdgeS003G039082Y * q11EdgeS003G039082Y) = N3.frac (320530808183486553796900000000000000) (1125980274431291365845598741113268081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G039082Y ^ 2) = (q11EdgeS003G039082Y * q11EdgeS003G039082Y) := pow_two q11EdgeS003G039082Y
  have hBridge16 : (q11EdgeS003G039082Y ^ 2) = N3.frac (320530808183486553796900000000000000) (1125980274431291365845598741113268081) := hBridge15.trans hBridge14
  have hInt17 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1125980274431291365845598741113268081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((24982468891022264357174760016118299660333489 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 7037376715195571036534992131957925506250000) * (7037376715195571036534992131957925506250000 : Int) = (26985786442169055318405385016118299660333489 : Int) * 7037376715195571036534992131957925506250000 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082P01U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (26985786442169055318405385016118299660333489) (7037376715195571036534992131957925506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082P01LogArgument = N3.frac (26985786442169055318405385016118299660333489) (7037376715195571036534992131957925506250000) := rfl
  have hInt23 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26985786442169055318405385016118299660333489 : Int) * 7037376715195571036534992131957925506250000 = (26985786442169055318405385016118299660333489 : Int) * 7037376715195571036534992131957925506250000 := rfl
  have hBridge26 : ((q11EdgeS003G039082P01U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082P01AtanArgument_exact : q11EdgeS003G039082P01U / q11EdgeS003G039082Y = q11EdgeS003G039082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G039082P01U = N3.frac (4998246581654637050183) (2652805442394065022500) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1415386007825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4998246581654637050183 : Int) * 1061122176957626009 * (1415386007825000000000 : Int) = (4998246581654637050183 : Int) * 2652805442394065022500 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082P01U / q11EdgeS003G039082Y) = N3.frac (4998246581654637050183) (1415386007825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082P01AtanArgument = N3.frac (4998246581654637050183) (1415386007825000000000) := rfl
  have hInt10 : (1415386007825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1415386007825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4998246581654637050183 : Int) * 1415386007825000000000 = (4998246581654637050183 : Int) * 1415386007825000000000 := rfl
  have hBridge13 : (q11EdgeS003G039082P01U / q11EdgeS003G039082Y) = q11EdgeS003G039082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082P01LogK : Int := 2
def q11EdgeS003G039082P01LogDown : Rat := ((527028521753 : Rat) / 549755813888)
def q11EdgeS003G039082P01LogUp : Rat := ((1054057043507 : Rat) / 1099511627776)
def q11EdgeS003G039082P01LogY : Rat := ((-22727292135 : Rat) / 1076784335641)
theorem q11EdgeS003G039082P01LogK_exact : logRed q11EdgeS003G039082P01LogArgument = q11EdgeS003G039082P01LogK := by
  have hBridge1 : q11EdgeS003G039082P01LogArgument = N3.frac (26985786442169055318405385016118299660333489) (7037376715195571036534992131957925506250000) := rfl
  have hInt2 : (7037376715195571036534992131957925506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2271388941620577709419548193270154584122591 : Int) * 26985786442169055318405385016118299660333489 + (8709952498823120257168755829549197335517923 : Int) * 7037376715195571036534992131957925506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082P01LogArgument.num = (26985786442169055318405385016118299660333489 : Int) ∧ q11EdgeS003G039082P01LogArgument.den = (7037376715195571036534992131957925506250000 : Nat) := N3.canonical hInt2 (-2271388941620577709419548193270154584122591) (8709952498823120257168755829549197335517923) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26985786442169055318405385016118299660333489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26985786442169055318405385016118299660333489 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26985786442169055318405385016118299660333489 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 7037376715195571036534992131957925506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7037376715195571036534992131957925506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7037376715195571036534992131957925506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26985786442169055318405385016118299660333489 : Int) * 1 * (28149506860782284146139968527831702025000000 : Int) = (26985786442169055318405385016118299660333489 : Int) * 7037376715195571036534992131957925506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082P01LogArgument / pow2z (2 : Int)) = N3.frac (26985786442169055318405385016118299660333489) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26985786442169055318405385016118299660333489 : Int) * 3 ≤ (4 : Int) * 28149506860782284146139968527831702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31640668116621970629343719062971909118999533 rfl
  have hBridge42 : (q11EdgeS003G039082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt45 : (2 : Int) * 28149506860782284146139968527831702025000000 ≤ (26985786442169055318405385016118299660333489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24658345604942597662936217992691494931000467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G039082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G039082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26985786442169055318405385016118299660333489 : Int) - (Nat.log2 7037376715195571036534992131957925506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G039082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G039082P01LogDown_exact : rdn (q11EdgeS003G039082P01LogArgument / pow2z q11EdgeS003G039082P01LogK) = q11EdgeS003G039082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G039082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P01LogArgument = N3.frac (26985786442169055318405385016118299660333489) (7037376715195571036534992131957925506250000) := rfl
  have hInt10 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26985786442169055318405385016118299660333489 : Int) * 1 * (28149506860782284146139968527831702025000000 : Int) = (26985786442169055318405385016118299660333489 : Int) * 7037376715195571036534992131957925506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P01LogArgument / pow2z q11EdgeS003G039082P01LogK) = N3.frac (26985786442169055318405385016118299660333489) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28149506860782284146139968527831702025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1054057043506 : Int) * 28149506860782284146139968527831702025000000 ≤ (26985786442169055318405385016118299660333489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16772135894183983210060543303169089745390464 rfl
  have hInt18 : (26985786442169055318405385016118299660333489 : Int) * 1099511627776 < ((1054057043506 : Int)+1) * 28149506860782284146139968527831702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11377370966598300936079425224662612279609535 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082P01LogArgument / pow2z q11EdgeS003G039082P01LogK)) = N3.frac (1054057043506) 1099511627776 := root129_rdn_cert (1054057043506 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P01LogDown = N3.frac (527028521753) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1054057043506 : Int) * 549755813888 = (527028521753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082P01LogArgument / pow2z q11EdgeS003G039082P01LogK)) = q11EdgeS003G039082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P01LogUp_exact : rup (q11EdgeS003G039082P01LogArgument / pow2z q11EdgeS003G039082P01LogK) = q11EdgeS003G039082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G039082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P01LogArgument = N3.frac (26985786442169055318405385016118299660333489) (7037376715195571036534992131957925506250000) := rfl
  have hInt10 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26985786442169055318405385016118299660333489 : Int) * 1 * (28149506860782284146139968527831702025000000 : Int) = (26985786442169055318405385016118299660333489 : Int) * 7037376715195571036534992131957925506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P01LogArgument / pow2z q11EdgeS003G039082P01LogK) = N3.frac (26985786442169055318405385016118299660333489) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28149506860782284146139968527831702025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1054057043507 : Int)-1) * 28149506860782284146139968527831702025000000 < (26985786442169055318405385016118299660333489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16772135894183983210060543303169089745390463 rfl
  have hInt18 : (26985786442169055318405385016118299660333489 : Int) * 1099511627776 ≤ (1054057043507 : Int) * 28149506860782284146139968527831702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11377370966598300936079425224662612279609536 rfl
  have hBridge19 : (rup (q11EdgeS003G039082P01LogArgument / pow2z q11EdgeS003G039082P01LogK)) = N3.frac (1054057043507) 1099511627776 := root129_rup_cert (1054057043507 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P01LogUp = N3.frac (1054057043507) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1054057043507 : Int) * 1099511627776 = (1054057043507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082P01LogArgument / pow2z q11EdgeS003G039082P01LogK)) = q11EdgeS003G039082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P01LogY_exact : logCoordinate q11EdgeS003G039082P01LogDown = q11EdgeS003G039082P01LogY := by
  have hBridge1 : q11EdgeS003G039082P01LogDown = N3.frac (527028521753) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((527028521753 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-22727292135 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082P01LogDown - (1 : Rat)) = N3.frac (-22727292135) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((527028521753 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1076784335641 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082P01LogDown + (1 : Rat)) = N3.frac (1076784335641) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-22727292135 : Int) * 549755813888 * (1076784335641 : Int) = (-22727292135 : Int) * 549755813888 * (1076784335641 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082P01LogDown - (1 : Rat)) / (q11EdgeS003G039082P01LogDown + (1 : Rat))) = N3.frac (-22727292135) (1076784335641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082P01LogDown = ((q11EdgeS003G039082P01LogDown - (1 : Rat)) / (q11EdgeS003G039082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082P01LogDown = N3.frac (-22727292135) (1076784335641) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hInt23 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-22727292135 : Int) * 1076784335641 = (-22727292135 : Int) * 1076784335641 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082P01LogDown = q11EdgeS003G039082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082P01LogH0 : Rat := ((23053903970800988431496836288101794469029795444971295902126657542614717760022609462470232877323987941169210974546006855236 : Rat) / 23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411)
def q11EdgeS003G039082P01LogH1 : Rat := ((19885596534604755128175313814131541181125691680566167607678281004646904899855192123687383533067691 : Rat) / 59640842890926127760797460112537288962232084497183218325506387718658779020636845083173807369191393)
def q11EdgeS003G039082P01LogH2 : Rat := ((17151546346890317676939582758524890055737388409541451370441789742610633376 : Rat) / 85730442241440358704559917585237072586411478265211373757251136968416081255)
def q11EdgeS003G039082P01LogH3 : Rat := ((2113294729534282709779542918510971926622376463153 : Rat) / 14787937334194463932674234090207124841714908697771)
def q11EdgeS003G039082P01LogH4 : Rat := ((12758758328570233867413716 : Rat) / 114786986042701144545207219)
def q11EdgeS003G039082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P01LogP1 : Rat := ((516529807789632858225 : Rat) / 1159464505481829742880881)
def q11EdgeS003G039082P01LogP2 : Rat := ((266803042335195065343155275938582950150625 : Rat) / 1344357939472223993879475826382465894701355336161)
def q11EdgeS003G039082P01LogP3 : Rat := ((137811724175087585311318141411419336074164776663065713020140625 : Rat) / 1558735313480733794628362137913401319752935968458388613768202490334837841)
def q11EdgeS003G039082P01LogP4 : Rat := ((71183863399315890306240934827928807703450255774246019950685980907200613710187890625 : Rat) / 1807298269422003871539316973107190574613093469611612676530496597535114515776874093429509314217921)
def q11EdgeS003G039082P01LogP5 : Rat := ((36768587279372118267415571934347245176476646832863755916771174313592562563195504165718145251002431640625 : Rat) / 2095498194213550415487083063675341463908319633760254751085761919606801388990630447596125153178244230744602401423978468401)
def q11EdgeS003G039082P01LogP6 : Rat := ((18992071320110419996155322090915092172378870586942376274583024177932101403934596714864287726744165666157484752186894775390625 : Rat) / 2429655777491881452910540532733373811604371755069861488498813700541043618108080681767725613965903165833902423558329689188455692516964559765541281)
theorem q11EdgeS003G039082P01LogH6_exact : hsum (q11EdgeS003G039082P01LogY ^ 2) 6 0 = q11EdgeS003G039082P01LogH6 := by
  have hBridge1 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hInt2 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22727292135 : Int) * (-22727292135 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1076784335641 * 1076784335641 := rfl
  have hBridge6 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01LogY ^ 2) = (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) := pow_two q11EdgeS003G039082P01LogY
  have hBridge8 : (q11EdgeS003G039082P01LogY ^ 2) = N3.frac (516529807789632858225) (1159464505481829742880881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082P01LogH5_exact : hsum (q11EdgeS003G039082P01LogY ^ 2) 5 1 = q11EdgeS003G039082P01LogH5 := by
  have hBridge1 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hInt2 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22727292135 : Int) * (-22727292135 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1076784335641 * 1076784335641 := rfl
  have hBridge6 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01LogY ^ 2) = (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) := pow_two q11EdgeS003G039082P01LogY
  have hBridge8 : (q11EdgeS003G039082P01LogY ^ 2) = N3.frac (516529807789632858225) (1159464505481829742880881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (516529807789632858225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1159464505481829742880881 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH6)) = q11EdgeS003G039082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P01LogY ^ 2) 5 0 q11EdgeS003G039082P01LogH6 q11EdgeS003G039082P01LogH5 q11EdgeS003G039082P01LogH6_exact hBridge32
theorem q11EdgeS003G039082P01LogH4_exact : hsum (q11EdgeS003G039082P01LogY ^ 2) 4 2 = q11EdgeS003G039082P01LogH4 := by
  have hBridge1 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hInt2 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22727292135 : Int) * (-22727292135 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1076784335641 * 1076784335641 := rfl
  have hBridge6 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01LogY ^ 2) = (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) := pow_two q11EdgeS003G039082P01LogY
  have hBridge8 : (q11EdgeS003G039082P01LogY ^ 2) = N3.frac (516529807789632858225) (1159464505481829742880881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P01LogH4 = N3.frac (12758758328570233867413716) (114786986042701144545207219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12754109560300127171689691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (516529807789632858225 : Int) * (1 : Int) * (12754109560300127171689691 : Int) = (516529807789632858225 : Int) * 1159464505481829742880881 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH5) = N3.frac (516529807789632858225) (12754109560300127171689691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12754109560300127171689691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114786986042701144545207219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12754109560300127171689691 + (516529807789632858225 : Int) * 9) * (114786986042701144545207219 : Int) = (12758758328570233867413716 : Int) * 9 * 12754109560300127171689691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH5)) = N3.frac (12758758328570233867413716) (114786986042701144545207219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114786986042701144545207219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114786986042701144545207219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12758758328570233867413716 : Int) * 114786986042701144545207219 = (12758758328570233867413716 : Int) * 114786986042701144545207219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH5)) = q11EdgeS003G039082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P01LogY ^ 2) 4 1 q11EdgeS003G039082P01LogH5 q11EdgeS003G039082P01LogH4 q11EdgeS003G039082P01LogH5_exact hBridge32
theorem q11EdgeS003G039082P01LogH3_exact : hsum (q11EdgeS003G039082P01LogY ^ 2) 3 3 = q11EdgeS003G039082P01LogH3 := by
  have hBridge1 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hInt2 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22727292135 : Int) * (-22727292135 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1076784335641 * 1076784335641 := rfl
  have hBridge6 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01LogY ^ 2) = (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) := pow_two q11EdgeS003G039082P01LogY
  have hBridge8 : (q11EdgeS003G039082P01LogY ^ 2) = N3.frac (516529807789632858225) (1159464505481829742880881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P01LogH3 = N3.frac (2113294729534282709779542918510971926622376463153) (14787937334194463932674234090207124841714908697771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P01LogH4 = N3.frac (12758758328570233867413716) (114786986042701144545207219) := rfl
  have hInt19 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114786986042701144545207219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14787937334194463932674234090207124841714908697771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (516529807789632858225 : Int) * (12758758328570233867413716 : Int) * (14787937334194463932674234090207124841714908697771 : Int) = (732253220787862254652334195668377805960934900 : Int) * 1159464505481829742880881 * 114786986042701144545207219 := rfl
  have hBridge23 : ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH4) = N3.frac (732253220787862254652334195668377805960934900) (14787937334194463932674234090207124841714908697771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14787937334194463932674234090207124841714908697771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14787937334194463932674234090207124841714908697771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14787937334194463932674234090207124841714908697771 + (732253220787862254652334195668377805960934900 : Int) * 7) * (14787937334194463932674234090207124841714908697771 : Int) = (2113294729534282709779542918510971926622376463153 : Int) * 7 * 14787937334194463932674234090207124841714908697771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH4)) = N3.frac (2113294729534282709779542918510971926622376463153) (14787937334194463932674234090207124841714908697771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14787937334194463932674234090207124841714908697771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14787937334194463932674234090207124841714908697771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2113294729534282709779542918510971926622376463153 : Int) * 14787937334194463932674234090207124841714908697771 = (2113294729534282709779542918510971926622376463153 : Int) * 14787937334194463932674234090207124841714908697771 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH4)) = q11EdgeS003G039082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P01LogY ^ 2) 3 2 q11EdgeS003G039082P01LogH4 q11EdgeS003G039082P01LogH3 q11EdgeS003G039082P01LogH4_exact hBridge32
theorem q11EdgeS003G039082P01LogH2_exact : hsum (q11EdgeS003G039082P01LogY ^ 2) 2 4 = q11EdgeS003G039082P01LogH2 := by
  have hBridge1 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hInt2 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22727292135 : Int) * (-22727292135 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1076784335641 * 1076784335641 := rfl
  have hBridge6 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01LogY ^ 2) = (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) := pow_two q11EdgeS003G039082P01LogY
  have hBridge8 : (q11EdgeS003G039082P01LogY ^ 2) = N3.frac (516529807789632858225) (1159464505481829742880881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P01LogH2 = N3.frac (17151546346890317676939582758524890055737388409541451370441789742610633376) (85730442241440358704559917585237072586411478265211373757251136968416081255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P01LogH3 = N3.frac (2113294729534282709779542918510971926622376463153) (14787937334194463932674234090207124841714908697771) := rfl
  have hInt19 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14787937334194463932674234090207124841714908697771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17146088448288071740911983517047414517282295653042274751450227393683216251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (516529807789632858225 : Int) * (2113294729534282709779542918510971926622376463153 : Int) * (17146088448288071740911983517047414517282295653042274751450227393683216251 : Int) = (1091579720449187205519848295495107691018551299835323798312469785483425 : Int) * 1159464505481829742880881 * 14787937334194463932674234090207124841714908697771 := rfl
  have hBridge23 : ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH3) = N3.frac (1091579720449187205519848295495107691018551299835323798312469785483425) (17146088448288071740911983517047414517282295653042274751450227393683216251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17146088448288071740911983517047414517282295653042274751450227393683216251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85730442241440358704559917585237072586411478265211373757251136968416081255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17146088448288071740911983517047414517282295653042274751450227393683216251 + (1091579720449187205519848295495107691018551299835323798312469785483425 : Int) * 5) * (85730442241440358704559917585237072586411478265211373757251136968416081255 : Int) = (17151546346890317676939582758524890055737388409541451370441789742610633376 : Int) * 5 * 17146088448288071740911983517047414517282295653042274751450227393683216251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH3)) = N3.frac (17151546346890317676939582758524890055737388409541451370441789742610633376) (85730442241440358704559917585237072586411478265211373757251136968416081255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85730442241440358704559917585237072586411478265211373757251136968416081255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85730442241440358704559917585237072586411478265211373757251136968416081255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17151546346890317676939582758524890055737388409541451370441789742610633376 : Int) * 85730442241440358704559917585237072586411478265211373757251136968416081255 = (17151546346890317676939582758524890055737388409541451370441789742610633376 : Int) * 85730442241440358704559917585237072586411478265211373757251136968416081255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH3)) = q11EdgeS003G039082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P01LogY ^ 2) 2 3 q11EdgeS003G039082P01LogH3 q11EdgeS003G039082P01LogH2 q11EdgeS003G039082P01LogH3_exact hBridge32
theorem q11EdgeS003G039082P01LogH1_exact : hsum (q11EdgeS003G039082P01LogY ^ 2) 1 5 = q11EdgeS003G039082P01LogH1 := by
  have hBridge1 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hInt2 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22727292135 : Int) * (-22727292135 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1076784335641 * 1076784335641 := rfl
  have hBridge6 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01LogY ^ 2) = (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) := pow_two q11EdgeS003G039082P01LogY
  have hBridge8 : (q11EdgeS003G039082P01LogY ^ 2) = N3.frac (516529807789632858225) (1159464505481829742880881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P01LogH1 = N3.frac (19885596534604755128175313814131541181125691680566167607678281004646904899855192123687383533067691) (59640842890926127760797460112537288962232084497183218325506387718658779020636845083173807369191393) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P01LogH2 = N3.frac (17151546346890317676939582758524890055737388409541451370441789742610633376) (85730442241440358704559917585237072586411478265211373757251136968416081255) := rfl
  have hInt19 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85730442241440358704559917585237072586411478265211373757251136968416081255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19880280963642042586932486704179096320744028165727739441835462572886259673545615027724602456397131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (516529807789632858225 : Int) * (17151546346890317676939582758524890055737388409541451370441789742610633376 : Int) * (19880280963642042586932486704179096320744028165727739441835462572886259673545615027724602456397131 : Int) = (1771856987570847080942369984148286793887838279476055280939477253548408769859031987593692223520 : Int) * 1159464505481829742880881 * 85730442241440358704559917585237072586411478265211373757251136968416081255 := rfl
  have hBridge23 : ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH2) = N3.frac (1771856987570847080942369984148286793887838279476055280939477253548408769859031987593692223520) (19880280963642042586932486704179096320744028165727739441835462572886259673545615027724602456397131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19880280963642042586932486704179096320744028165727739441835462572886259673545615027724602456397131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59640842890926127760797460112537288962232084497183218325506387718658779020636845083173807369191393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19880280963642042586932486704179096320744028165727739441835462572886259673545615027724602456397131 + (1771856987570847080942369984148286793887838279476055280939477253548408769859031987593692223520 : Int) * 3) * (59640842890926127760797460112537288962232084497183218325506387718658779020636845083173807369191393 : Int) = (19885596534604755128175313814131541181125691680566167607678281004646904899855192123687383533067691 : Int) * 3 * 19880280963642042586932486704179096320744028165727739441835462572886259673545615027724602456397131 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH2)) = N3.frac (19885596534604755128175313814131541181125691680566167607678281004646904899855192123687383533067691) (59640842890926127760797460112537288962232084497183218325506387718658779020636845083173807369191393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59640842890926127760797460112537288962232084497183218325506387718658779020636845083173807369191393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59640842890926127760797460112537288962232084497183218325506387718658779020636845083173807369191393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19885596534604755128175313814131541181125691680566167607678281004646904899855192123687383533067691 : Int) * 59640842890926127760797460112537288962232084497183218325506387718658779020636845083173807369191393 = (19885596534604755128175313814131541181125691680566167607678281004646904899855192123687383533067691 : Int) * 59640842890926127760797460112537288962232084497183218325506387718658779020636845083173807369191393 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH2)) = q11EdgeS003G039082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P01LogY ^ 2) 1 4 q11EdgeS003G039082P01LogH2 q11EdgeS003G039082P01LogH1 q11EdgeS003G039082P01LogH2_exact hBridge32
theorem q11EdgeS003G039082P01LogH0_exact : hsum (q11EdgeS003G039082P01LogY ^ 2) 0 6 = q11EdgeS003G039082P01LogH0 := by
  have hBridge1 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hInt2 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22727292135 : Int) * (-22727292135 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1076784335641 * 1076784335641 := rfl
  have hBridge6 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01LogY ^ 2) = (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) := pow_two q11EdgeS003G039082P01LogY
  have hBridge8 : (q11EdgeS003G039082P01LogY ^ 2) = N3.frac (516529807789632858225) (1159464505481829742880881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P01LogH0 = N3.frac (23053903970800988431496836288101794469029795444971295902126657542614717760022609462470232877323987941169210974546006855236) (23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P01LogH1 = N3.frac (19885596534604755128175313814131541181125691680566167607678281004646904899855192123687383533067691) (59640842890926127760797460112537288962232084497183218325506387718658779020636845083173807369191393) := rfl
  have hInt19 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59640842890926127760797460112537288962232084497183218325506387718658779020636845083173807369191393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (516529807789632858225 : Int) * (19885596534604755128175313814131541181125691680566167607678281004646904899855192123687383533067691 : Int) * (23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411 : Int) = (3423834451933861138922587673038366038279473608493640183276426939902481125674538912856192363301402978584558882243702825 : Int) * 1159464505481829742880881 * 59640842890926127760797460112537288962232084497183218325506387718658779020636845083173807369191393 := rfl
  have hBridge23 : ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH1) = N3.frac (3423834451933861138922587673038366038279473608493640183276426939902481125674538912856192363301402978584558882243702825) (23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411 + (3423834451933861138922587673038366038279473608493640183276426939902481125674538912856192363301402978584558882243702825 : Int) * 1) * (23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411 : Int) = (23053903970800988431496836288101794469029795444971295902126657542614717760022609462470232877323987941169210974546006855236 : Int) * 1 * 23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH1)) = N3.frac (23053903970800988431496836288101794469029795444971295902126657542614717760022609462470232877323987941169210974546006855236) (23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23053903970800988431496836288101794469029795444971295902126657542614717760022609462470232877323987941169210974546006855236 : Int) * 23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411 = (23053903970800988431496836288101794469029795444971295902126657542614717760022609462470232877323987941169210974546006855236 : Int) * 23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P01LogY ^ 2) * q11EdgeS003G039082P01LogH1)) = q11EdgeS003G039082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P01LogY ^ 2) 0 5 q11EdgeS003G039082P01LogH1 q11EdgeS003G039082P01LogH0 q11EdgeS003G039082P01LogH1_exact hBridge32
theorem q11EdgeS003G039082P01LogP0_exact : (q11EdgeS003G039082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P01LogP0 := by
  have hBridge1 : q11EdgeS003G039082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082P01LogP1_exact : (q11EdgeS003G039082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P01LogP1 := by
  have hBridge1 : q11EdgeS003G039082P01LogP1 = N3.frac (516529807789632858225) (1159464505481829742880881) := rfl
  have hBridge2 : q11EdgeS003G039082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hInt4 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22727292135 : Int) * (-22727292135 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1076784335641 * 1076784335641 := rfl
  have hBridge8 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P01LogY ^ 2) = (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) := pow_two q11EdgeS003G039082P01LogY
  have hBridge10 : (q11EdgeS003G039082P01LogY ^ 2) = N3.frac (516529807789632858225) (1159464505481829742880881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (516529807789632858225 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1 * 1159464505481829742880881 := rfl
  have hBridge15 : (q11EdgeS003G039082P01LogP0 * (q11EdgeS003G039082P01LogY ^ 2)) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (516529807789632858225 : Int) * 1159464505481829742880881 = (516529807789632858225 : Int) * 1159464505481829742880881 := rfl
  have hBridge19 : (q11EdgeS003G039082P01LogP0 * (q11EdgeS003G039082P01LogY ^ 2)) = q11EdgeS003G039082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P01LogY ^ 2) 0 q11EdgeS003G039082P01LogP0 q11EdgeS003G039082P01LogP1 q11EdgeS003G039082P01LogP0_exact hBridge19
theorem q11EdgeS003G039082P01LogP2_exact : (q11EdgeS003G039082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P01LogP2 := by
  have hBridge1 : q11EdgeS003G039082P01LogP2 = N3.frac (266803042335195065343155275938582950150625) (1344357939472223993879475826382465894701355336161) := rfl
  have hBridge2 : q11EdgeS003G039082P01LogP1 = N3.frac (516529807789632858225) (1159464505481829742880881) := rfl
  have hBridge3 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hInt4 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22727292135 : Int) * (-22727292135 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1076784335641 * 1076784335641 := rfl
  have hBridge8 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P01LogY ^ 2) = (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) := pow_two q11EdgeS003G039082P01LogY
  have hBridge10 : (q11EdgeS003G039082P01LogY ^ 2) = N3.frac (516529807789632858225) (1159464505481829742880881) := hBridge9.trans hBridge8
  have hInt11 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1344357939472223993879475826382465894701355336161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (516529807789632858225 : Int) * (516529807789632858225 : Int) * (1344357939472223993879475826382465894701355336161 : Int) = (266803042335195065343155275938582950150625 : Int) * 1159464505481829742880881 * 1159464505481829742880881 := rfl
  have hBridge15 : (q11EdgeS003G039082P01LogP1 * (q11EdgeS003G039082P01LogY ^ 2)) = N3.frac (266803042335195065343155275938582950150625) (1344357939472223993879475826382465894701355336161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1344357939472223993879475826382465894701355336161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1344357939472223993879475826382465894701355336161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (266803042335195065343155275938582950150625 : Int) * 1344357939472223993879475826382465894701355336161 = (266803042335195065343155275938582950150625 : Int) * 1344357939472223993879475826382465894701355336161 := rfl
  have hBridge19 : (q11EdgeS003G039082P01LogP1 * (q11EdgeS003G039082P01LogY ^ 2)) = q11EdgeS003G039082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P01LogY ^ 2) 1 q11EdgeS003G039082P01LogP1 q11EdgeS003G039082P01LogP2 q11EdgeS003G039082P01LogP1_exact hBridge19
theorem q11EdgeS003G039082P01LogP3_exact : (q11EdgeS003G039082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P01LogP3 := by
  have hBridge1 : q11EdgeS003G039082P01LogP3 = N3.frac (137811724175087585311318141411419336074164776663065713020140625) (1558735313480733794628362137913401319752935968458388613768202490334837841) := rfl
  have hBridge2 : q11EdgeS003G039082P01LogP2 = N3.frac (266803042335195065343155275938582950150625) (1344357939472223993879475826382465894701355336161) := rfl
  have hBridge3 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hInt4 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22727292135 : Int) * (-22727292135 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1076784335641 * 1076784335641 := rfl
  have hBridge8 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P01LogY ^ 2) = (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) := pow_two q11EdgeS003G039082P01LogY
  have hBridge10 : (q11EdgeS003G039082P01LogY ^ 2) = N3.frac (516529807789632858225) (1159464505481829742880881) := hBridge9.trans hBridge8
  have hInt11 : (1344357939472223993879475826382465894701355336161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1558735313480733794628362137913401319752935968458388613768202490334837841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (266803042335195065343155275938582950150625 : Int) * (516529807789632858225 : Int) * (1558735313480733794628362137913401319752935968458388613768202490334837841 : Int) = (137811724175087585311318141411419336074164776663065713020140625 : Int) * 1344357939472223993879475826382465894701355336161 * 1159464505481829742880881 := rfl
  have hBridge15 : (q11EdgeS003G039082P01LogP2 * (q11EdgeS003G039082P01LogY ^ 2)) = N3.frac (137811724175087585311318141411419336074164776663065713020140625) (1558735313480733794628362137913401319752935968458388613768202490334837841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1558735313480733794628362137913401319752935968458388613768202490334837841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1558735313480733794628362137913401319752935968458388613768202490334837841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137811724175087585311318141411419336074164776663065713020140625 : Int) * 1558735313480733794628362137913401319752935968458388613768202490334837841 = (137811724175087585311318141411419336074164776663065713020140625 : Int) * 1558735313480733794628362137913401319752935968458388613768202490334837841 := rfl
  have hBridge19 : (q11EdgeS003G039082P01LogP2 * (q11EdgeS003G039082P01LogY ^ 2)) = q11EdgeS003G039082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P01LogY ^ 2) 2 q11EdgeS003G039082P01LogP2 q11EdgeS003G039082P01LogP3 q11EdgeS003G039082P01LogP2_exact hBridge19
theorem q11EdgeS003G039082P01LogP4_exact : (q11EdgeS003G039082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P01LogP4 := by
  have hBridge1 : q11EdgeS003G039082P01LogP4 = N3.frac (71183863399315890306240934827928807703450255774246019950685980907200613710187890625) (1807298269422003871539316973107190574613093469611612676530496597535114515776874093429509314217921) := rfl
  have hBridge2 : q11EdgeS003G039082P01LogP3 = N3.frac (137811724175087585311318141411419336074164776663065713020140625) (1558735313480733794628362137913401319752935968458388613768202490334837841) := rfl
  have hBridge3 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hInt4 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22727292135 : Int) * (-22727292135 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1076784335641 * 1076784335641 := rfl
  have hBridge8 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P01LogY ^ 2) = (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) := pow_two q11EdgeS003G039082P01LogY
  have hBridge10 : (q11EdgeS003G039082P01LogY ^ 2) = N3.frac (516529807789632858225) (1159464505481829742880881) := hBridge9.trans hBridge8
  have hInt11 : (1558735313480733794628362137913401319752935968458388613768202490334837841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1807298269422003871539316973107190574613093469611612676530496597535114515776874093429509314217921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137811724175087585311318141411419336074164776663065713020140625 : Int) * (516529807789632858225 : Int) * (1807298269422003871539316973107190574613093469611612676530496597535114515776874093429509314217921 : Int) = (71183863399315890306240934827928807703450255774246019950685980907200613710187890625 : Int) * 1558735313480733794628362137913401319752935968458388613768202490334837841 * 1159464505481829742880881 := rfl
  have hBridge15 : (q11EdgeS003G039082P01LogP3 * (q11EdgeS003G039082P01LogY ^ 2)) = N3.frac (71183863399315890306240934827928807703450255774246019950685980907200613710187890625) (1807298269422003871539316973107190574613093469611612676530496597535114515776874093429509314217921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1807298269422003871539316973107190574613093469611612676530496597535114515776874093429509314217921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1807298269422003871539316973107190574613093469611612676530496597535114515776874093429509314217921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71183863399315890306240934827928807703450255774246019950685980907200613710187890625 : Int) * 1807298269422003871539316973107190574613093469611612676530496597535114515776874093429509314217921 = (71183863399315890306240934827928807703450255774246019950685980907200613710187890625 : Int) * 1807298269422003871539316973107190574613093469611612676530496597535114515776874093429509314217921 := rfl
  have hBridge19 : (q11EdgeS003G039082P01LogP3 * (q11EdgeS003G039082P01LogY ^ 2)) = q11EdgeS003G039082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P01LogY ^ 2) 3 q11EdgeS003G039082P01LogP3 q11EdgeS003G039082P01LogP4 q11EdgeS003G039082P01LogP3_exact hBridge19
theorem q11EdgeS003G039082P01LogP5_exact : (q11EdgeS003G039082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P01LogP5 := by
  have hBridge1 : q11EdgeS003G039082P01LogP5 = N3.frac (36768587279372118267415571934347245176476646832863755916771174313592562563195504165718145251002431640625) (2095498194213550415487083063675341463908319633760254751085761919606801388990630447596125153178244230744602401423978468401) := rfl
  have hBridge2 : q11EdgeS003G039082P01LogP4 = N3.frac (71183863399315890306240934827928807703450255774246019950685980907200613710187890625) (1807298269422003871539316973107190574613093469611612676530496597535114515776874093429509314217921) := rfl
  have hBridge3 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hInt4 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22727292135 : Int) * (-22727292135 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1076784335641 * 1076784335641 := rfl
  have hBridge8 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P01LogY ^ 2) = (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) := pow_two q11EdgeS003G039082P01LogY
  have hBridge10 : (q11EdgeS003G039082P01LogY ^ 2) = N3.frac (516529807789632858225) (1159464505481829742880881) := hBridge9.trans hBridge8
  have hInt11 : (1807298269422003871539316973107190574613093469611612676530496597535114515776874093429509314217921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2095498194213550415487083063675341463908319633760254751085761919606801388990630447596125153178244230744602401423978468401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71183863399315890306240934827928807703450255774246019950685980907200613710187890625 : Int) * (516529807789632858225 : Int) * (2095498194213550415487083063675341463908319633760254751085761919606801388990630447596125153178244230744602401423978468401 : Int) = (36768587279372118267415571934347245176476646832863755916771174313592562563195504165718145251002431640625 : Int) * 1807298269422003871539316973107190574613093469611612676530496597535114515776874093429509314217921 * 1159464505481829742880881 := rfl
  have hBridge15 : (q11EdgeS003G039082P01LogP4 * (q11EdgeS003G039082P01LogY ^ 2)) = N3.frac (36768587279372118267415571934347245176476646832863755916771174313592562563195504165718145251002431640625) (2095498194213550415487083063675341463908319633760254751085761919606801388990630447596125153178244230744602401423978468401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2095498194213550415487083063675341463908319633760254751085761919606801388990630447596125153178244230744602401423978468401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2095498194213550415487083063675341463908319633760254751085761919606801388990630447596125153178244230744602401423978468401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36768587279372118267415571934347245176476646832863755916771174313592562563195504165718145251002431640625 : Int) * 2095498194213550415487083063675341463908319633760254751085761919606801388990630447596125153178244230744602401423978468401 = (36768587279372118267415571934347245176476646832863755916771174313592562563195504165718145251002431640625 : Int) * 2095498194213550415487083063675341463908319633760254751085761919606801388990630447596125153178244230744602401423978468401 := rfl
  have hBridge19 : (q11EdgeS003G039082P01LogP4 * (q11EdgeS003G039082P01LogY ^ 2)) = q11EdgeS003G039082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P01LogY ^ 2) 4 q11EdgeS003G039082P01LogP4 q11EdgeS003G039082P01LogP5 q11EdgeS003G039082P01LogP4_exact hBridge19
theorem q11EdgeS003G039082P01LogP6_exact : (q11EdgeS003G039082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P01LogP6 := by
  have hBridge1 : q11EdgeS003G039082P01LogP6 = N3.frac (18992071320110419996155322090915092172378870586942376274583024177932101403934596714864287726744165666157484752186894775390625) (2429655777491881452910540532733373811604371755069861488498813700541043618108080681767725613965903165833902423558329689188455692516964559765541281) := rfl
  have hBridge2 : q11EdgeS003G039082P01LogP5 = N3.frac (36768587279372118267415571934347245176476646832863755916771174313592562563195504165718145251002431640625) (2095498194213550415487083063675341463908319633760254751085761919606801388990630447596125153178244230744602401423978468401) := rfl
  have hBridge3 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hInt4 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22727292135 : Int) * (-22727292135 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1076784335641 * 1076784335641 := rfl
  have hBridge8 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P01LogY ^ 2) = (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) := pow_two q11EdgeS003G039082P01LogY
  have hBridge10 : (q11EdgeS003G039082P01LogY ^ 2) = N3.frac (516529807789632858225) (1159464505481829742880881) := hBridge9.trans hBridge8
  have hInt11 : (2095498194213550415487083063675341463908319633760254751085761919606801388990630447596125153178244230744602401423978468401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2429655777491881452910540532733373811604371755069861488498813700541043618108080681767725613965903165833902423558329689188455692516964559765541281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36768587279372118267415571934347245176476646832863755916771174313592562563195504165718145251002431640625 : Int) * (516529807789632858225 : Int) * (2429655777491881452910540532733373811604371755069861488498813700541043618108080681767725613965903165833902423558329689188455692516964559765541281 : Int) = (18992071320110419996155322090915092172378870586942376274583024177932101403934596714864287726744165666157484752186894775390625 : Int) * 2095498194213550415487083063675341463908319633760254751085761919606801388990630447596125153178244230744602401423978468401 * 1159464505481829742880881 := rfl
  have hBridge15 : (q11EdgeS003G039082P01LogP5 * (q11EdgeS003G039082P01LogY ^ 2)) = N3.frac (18992071320110419996155322090915092172378870586942376274583024177932101403934596714864287726744165666157484752186894775390625) (2429655777491881452910540532733373811604371755069861488498813700541043618108080681767725613965903165833902423558329689188455692516964559765541281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2429655777491881452910540532733373811604371755069861488498813700541043618108080681767725613965903165833902423558329689188455692516964559765541281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2429655777491881452910540532733373811604371755069861488498813700541043618108080681767725613965903165833902423558329689188455692516964559765541281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18992071320110419996155322090915092172378870586942376274583024177932101403934596714864287726744165666157484752186894775390625 : Int) * 2429655777491881452910540532733373811604371755069861488498813700541043618108080681767725613965903165833902423558329689188455692516964559765541281 = (18992071320110419996155322090915092172378870586942376274583024177932101403934596714864287726744165666157484752186894775390625 : Int) * 2429655777491881452910540532733373811604371755069861488498813700541043618108080681767725613965903165833902423558329689188455692516964559765541281 := rfl
  have hBridge19 : (q11EdgeS003G039082P01LogP5 * (q11EdgeS003G039082P01LogY ^ 2)) = q11EdgeS003G039082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P01LogY ^ 2) 5 q11EdgeS003G039082P01LogP5 q11EdgeS003G039082P01LogP6 q11EdgeS003G039082P01LogP5_exact hBridge19
def q11EdgeS003G039082P01LogPositive : QI := ⟨((1477825897895 : Rat) / 1099511627776), ((1477825897897 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082P01LogPositive_exact : logPos q11EdgeS003G039082P01LogArgument q11EdgeS003G039082P01LogK = q11EdgeS003G039082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082P01LogArgument q11EdgeS003G039082P01LogK q11EdgeS003G039082P01LogDown q11EdgeS003G039082P01LogUp q11EdgeS003G039082P01LogY q11EdgeS003G039082P01LogH0 q11EdgeS003G039082P01LogP6 q11EdgeS003G039082P01LogPositive
    q11EdgeS003G039082P01LogDown_exact q11EdgeS003G039082P01LogUp_exact q11EdgeS003G039082P01LogY_exact q11EdgeS003G039082P01LogH0_exact q11EdgeS003G039082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P01LogDown = N3.frac (527028521753) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G039082P01LogUp = N3.frac (1054057043507) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082P01LogY = N3.frac (-22727292135) (1076784335641) := rfl
  have hBridge7 : q11EdgeS003G039082P01LogH0 = N3.frac (23053903970800988431496836288101794469029795444971295902126657542614717760022609462470232877323987941169210974546006855236) (23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411) := rfl
  have hBridge8 : q11EdgeS003G039082P01LogP6 = N3.frac (18992071320110419996155322090915092172378870586942376274583024177932101403934596714864287726744165666157484752186894775390625) (2429655777491881452910540532733373811604371755069861488498813700541043618108080681767725613965903165833902423558329689188455692516964559765541281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (527028521753 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 527028521752 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1076784335641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1076784335640 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-22727292135 : Int) * 1 < (0 : Int) * 1076784335641 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22727292134 rfl
  have hBridge16 : q11EdgeS003G039082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G039082P01LogY) = N3.frac (22727292135) (1076784335641) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-22727292135) (1076784335641))
  have hInt18 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24820395939824683820821300795502990037211743697883335815006755692199171341482432198973940974060175810228845839204130322106854462380451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-22727292135 : Int) * (23053903970800988431496836288101794469029795444971295902126657542614717760022609462470232877323987941169210974546006855236 : Int) * (24820395939824683820821300795502990037211743697883335815006755692199171341482432198973940974060175810228845839204130322106854462380451 : Int) = (-523952810396630574029384033647958507515367371097154958657160913742105902282606669458576301344423890982169851285955146796661226368860 : Int) * 1076784335641 * 23050480136349054570357913700428756102991515971362802261943381115674815278896934923557376684960686538190626415663763152411 := rfl
  have hBridge22 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogH0) = N3.frac (-523952810396630574029384033647958507515367371097154958657160913742105902282606669458576301344423890982169851285955146796661226368860) (24820395939824683820821300795502990037211743697883335815006755692199171341482432198973940974060175810228845839204130322106854462380451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24820395939824683820821300795502990037211743697883335815006755692199171341482432198973940974060175810228845839204130322106854462380451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24820395939824683820821300795502990037211743697883335815006755692199171341482432198973940974060175810228845839204130322106854462380451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-523952810396630574029384033647958507515367371097154958657160913742105902282606669458576301344423890982169851285955146796661226368860 : Int) * (24820395939824683820821300795502990037211743697883335815006755692199171341482432198973940974060175810228845839204130322106854462380451 : Int) = (-1047905620793261148058768067295917015030734742194309917314321827484211804565213338917152602688847781964339702571910293593322452737720 : Int) * 1 * 24820395939824683820821300795502990037211743697883335815006755692199171341482432198973940974060175810228845839204130322106854462380451 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogH0)) = N3.frac (-1047905620793261148058768067295917015030734742194309917314321827484211804565213338917152602688847781964339702571910293593322452737720) (24820395939824683820821300795502990037211743697883335815006755692199171341482432198973940974060175810228845839204130322106854462380451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2429655777491881452910540532733373811604371755069861488498813700541043618108080681767725613965903165833902423558329689188455692516964559765541281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2616215282202912891543406213345508133516921336614085976435086472953716374577312574250886766709853871648997270905675821584437283313644258609080406986345096121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22727292135 : Int) * (18992071320110419996155322090915092172378870586942376274583024177932101403934596714864287726744165666157484752186894775390625 : Int) * (2616215282202912891543406213345508133516921336614085976435086472953716374577312574250886766709853871648997270905675821584437283313644258609080406986345096121 : Int) = (431638353140904615710167581995246329282106369730798302003541365803631088801665217972131964044409705501598038879759637678807943115234375 : Int) * 1076784335641 * 2429655777491881452910540532733373811604371755069861488498813700541043618108080681767725613965903165833902423558329689188455692516964559765541281 := rfl
  have hBridge32 : ((-q11EdgeS003G039082P01LogY) * q11EdgeS003G039082P01LogP6) = N3.frac (431638353140904615710167581995246329282106369730798302003541365803631088801665217972131964044409705501598038879759637678807943115234375) (2616215282202912891543406213345508133516921336614085976435086472953716374577312574250886766709853871648997270905675821584437283313644258609080406986345096121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1076784335641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-22727292135 : Int) * (-22727292135 : Int) * (1159464505481829742880881 : Int) = (516529807789632858225 : Int) * 1076784335641 * 1076784335641 := rfl
  have hBridge37 : (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) = N3.frac (516529807789632858225) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G039082P01LogY ^ 2) = (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogY) := pow_two q11EdgeS003G039082P01LogY
  have hBridge39 : (q11EdgeS003G039082P01LogY ^ 2) = N3.frac (516529807789632858225) (1159464505481829742880881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1159464505481829742880881 - (516529807789632858225 : Int) * 1) * (1159464505481829742880881 : Int) = (1158947975674040110022656 : Int) * 1 * 1159464505481829742880881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G039082P01LogY ^ 2)) = N3.frac (1158947975674040110022656) (1159464505481829742880881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2616215282202912891543406213345508133516921336614085976435086472953716374577312574250886766709853871648997270905675821584437283313644258609080406986345096121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1159464505481829742880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2615049784535271052658311231593487029569106845974084307885746711447935548784267904087252414366648302599789711671554560566234159899616886926480722599027408896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1158947975674040110022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (431638353140904615710167581995246329282106369730798302003541365803631088801665217972131964044409705501598038879759637678807943115234375 : Int) * 1159464505481829742880881 * (2615049784535271052658311231593487029569106845974084307885746711447935548784267904087252414366648302599789711671554560566234159899616886926480722599027408896 : Int) = (431638353140904615710167581995246329282106369730798302003541365803631088801665217972131964044409705501598038879759637678807943115234375 : Int) * 2616215282202912891543406213345508133516921336614085976435086472953716374577312574250886766709853871648997270905675821584437283313644258609080406986345096121 * (1158947975674040110022656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G039082P01LogY) * q11EdgeS003G039082P01LogP6) / ((1 : Rat) - (q11EdgeS003G039082P01LogY ^ 2))) = N3.frac (431638353140904615710167581995246329282106369730798302003541365803631088801665217972131964044409705501598038879759637678807943115234375) (2615049784535271052658311231593487029569106845974084307885746711447935548784267904087252414366648302599789711671554560566234159899616886926480722599027408896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2615049784535271052658311231593487029569106845974084307885746711447935548784267904087252414366648302599789711671554560566234159899616886926480722599027408896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1307524892267635526329155615796743514784553422987042153942873355723967774392133952043626207183324151299894855835777280283117079949808443463240361299513704448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (431638353140904615710167581995246329282106369730798302003541365803631088801665217972131964044409705501598038879759637678807943115234375 : Int) * (1307524892267635526329155615796743514784553422987042153942873355723967774392133952043626207183324151299894855835777280283117079949808443463240361299513704448 : Int) = (431638353140904615710167581995246329282106369730798302003541365803631088801665217972131964044409705501598038879759637678807943115234375 : Int) * 1 * 2615049784535271052658311231593487029569106845974084307885746711447935548784267904087252414366648302599789711671554560566234159899616886926480722599027408896 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G039082P01LogY) * q11EdgeS003G039082P01LogP6) / ((1 : Rat) - (q11EdgeS003G039082P01LogY ^ 2)))) = N3.frac (431638353140904615710167581995246329282106369730798302003541365803631088801665217972131964044409705501598038879759637678807943115234375) (1307524892267635526329155615796743514784553422987042153942873355723967774392133952043626207183324151299894855835777280283117079949808443463240361299513704448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G039082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G039082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G039082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G039082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1054057043507 : Int) * 549755813888 - (527028521753 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G039082P01LogUp - q11EdgeS003G039082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1054057043506 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (527028521753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1054057043506 : Int) = (1 : Int) * 1099511627776 * (527028521753 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G039082P01LogUp - q11EdgeS003G039082P01LogDown) / q11EdgeS003G039082P01LogDown) = N3.frac (1) (1054057043506) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24820395939824683820821300795502990037211743697883335815006755692199171341482432198973940974060175810228845839204130322106854462380451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1307524892267635526329155615796743514784553422987042153942873355723967774392133952043626207183324151299894855835777280283117079949808443463240361299513704448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1047905620793261148058768067295917015030734742194309917314321827484211804565213338917152602688847781964339702571910293593322452737720 : Int) * 1307524892267635526329155615796743514784553422987042153942873355723967774392133952043626207183324151299894855835777280283117079949808443463240361299513704448 - (431638353140904615710167581995246329282106369730798302003541365803631088801665217972131964044409705501598038879759637678807943115234375 : Int) * 24820395939824683820821300795502990037211743697883335815006755692199171341482432198973940974060175810228845839204130322106854462380451) * (14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928 : Int) = (-607234048957899160565614928798658545499292517863491174670033842477497426337780043982309894693635310697942093905906412354896732241506536533193339093480470285 : Int) * 24820395939824683820821300795502990037211743697883335815006755692199171341482432198973940974060175810228845839204130322106854462380451 * 1307524892267635526329155615796743514784553422987042153942873355723967774392133952043626207183324151299894855835777280283117079949808443463240361299513704448 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P01LogY) * q11EdgeS003G039082P01LogP6) / ((1 : Rat) - (q11EdgeS003G039082P01LogY ^ 2))))) = N3.frac (-607234048957899160565614928798658545499292517863491174670033842477497426337780043982309894693635310697942093905906412354896732241506536533193339093480470285) (14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G039082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6858240992996211428461414229280556994738620592526180121122172790986845740467774139633125438221247512959882456871771852070945682262369574592420565745664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-607234048957899160565614928798658545499292517863491174670033842477497426337780043982309894693635310697942093905906412354896732241506536533193339093480470285 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928) * (6858240992996211428461414229280556994738620592526180121122172790986845740467774139633125438221247512959882456871771852070945682262369574592420565745664000000000000000000000 : Int) = (9217989057522665240833569137951924093723991684757707595320702452214542069636971616446905578152027592514153892728225740468812929193353300818010229371571967571373969055595151 : Int) * 14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P01LogY) * q11EdgeS003G039082P01LogP6) / ((1 : Rat) - (q11EdgeS003G039082P01LogY ^ 2))))) + ((q11EdgeS003G039082P01LogK : Rat) * L2.lo)) = N3.frac (9217989057522665240833569137951924093723991684757707595320702452214542069636971616446905578152027592514153892728225740468812929193353300818010229371571967571373969055595151) (6858240992996211428461414229280556994738620592526180121122172790986845740467774139633125438221247512959882456871771852070945682262369574592420565745664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24820395939824683820821300795502990037211743697883335815006755692199171341482432198973940974060175810228845839204130322106854462380451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1307524892267635526329155615796743514784553422987042153942873355723967774392133952043626207183324151299894855835777280283117079949808443463240361299513704448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1047905620793261148058768067295917015030734742194309917314321827484211804565213338917152602688847781964339702571910293593322452737720 : Int) * 1307524892267635526329155615796743514784553422987042153942873355723967774392133952043626207183324151299894855835777280283117079949808443463240361299513704448 + (431638353140904615710167581995246329282106369730798302003541365803631088801665217972131964044409705501598038879759637678807943115234375 : Int) * 24820395939824683820821300795502990037211743697883335815006755692199171341482432198973940974060175810228845839204130322106854462380451) * (14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928 : Int) = (-607234048957899160556118885029558643953668831059595755425827502343419863693702133934630010739998675902555190696929398833861575386151824504259564344945314035 : Int) * 24820395939824683820821300795502990037211743697883335815006755692199171341482432198973940974060175810228845839204130322106854462380451 * 1307524892267635526329155615796743514784553422987042153942873355723967774392133952043626207183324151299894855835777280283117079949808443463240361299513704448 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P01LogY) * q11EdgeS003G039082P01LogP6) / ((1 : Rat) - (q11EdgeS003G039082P01LogY ^ 2))))) = N3.frac (-607234048957899160556118885029558643953668831059595755425827502343419863693702133934630010739998675902555190696929398833861575386151824504259564344945314035) (14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1054057043506 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-607234048957899160556118885029558643953668831059595755425827502343419863693702133934630010739998675902555190696929398833861575386151824504259564344945314035 : Int) * 1054057043506 + (1 : Int) * 14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928) * (14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928 : Int) = (-607234048944254003585198155303610764174230222921350857863005994279568404913918801681194171449997979423857867248488669853995026342750751130390034827539810547 : Int) * 14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928 * 1054057043506 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P01LogY) * q11EdgeS003G039082P01LogP6) / ((1 : Rat) - (q11EdgeS003G039082P01LogY ^ 2))))) + ((q11EdgeS003G039082P01LogUp - q11EdgeS003G039082P01LogDown) / q11EdgeS003G039082P01LogDown)) = N3.frac (-607234048944254003585198155303610764174230222921350857863005994279568404913918801681194171449997979423857867248488669853995026342750751130390034827539810547) (14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G039082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6858240992996211428461414229280556994738620592526180121122172790986845740467774139633125438221247512959882456871771852070945682262369574592420565745664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-607234048944254003585198155303610764174230222921350857863005994279568404913918801681194171449997979423857867248488669853995026342750751130390034827539810547 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928) * (6858240992996211428461414229280556994738620592526180121122172790986845740467774139633125438221247512959882456871771852070945682262369574592420565745664000000000000000000000 : Int) = (9217989057529171758725063088378471984818344272691089951073784738812577857605895402670814486175987838704722818211667509987426454930707047980367502485221548285690951300367729 : Int) * 14382773814943990789620711773764178662630087652857463693371606912963645518313473472479888279016565664298843414193550083114287879447892878095643974294650748928 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P01LogY) * q11EdgeS003G039082P01LogP6) / ((1 : Rat) - (q11EdgeS003G039082P01LogY ^ 2))))) + ((q11EdgeS003G039082P01LogUp - q11EdgeS003G039082P01LogDown) / q11EdgeS003G039082P01LogDown)) + ((q11EdgeS003G039082P01LogK : Rat) * L2.hi)) = N3.frac (9217989057529171758725063088378471984818344272691089951073784738812577857605895402670814486175987838704722818211667509987426454930707047980367502485221548285690951300367729) (6858240992996211428461414229280556994738620592526180121122172790986845740467774139633125438221247512959882456871771852070945682262369574592420565745664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6858240992996211428461414229280556994738620592526180121122172790986845740467774139633125438221247512959882456871771852070945682262369574592420565745664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1477825897895 : Int) * 6858240992996211428461414229280556994738620592526180121122172790986845740467774139633125438221247512959882456871771852070945682262369574592420565745664000000000000000000000 ≤ (9217989057522665240833569137951924093723991684757707595320702452214542069636971616446905578152027592514153892728225740468812929193353300818010229371571967571373969055595151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3179196363602624225288618506334914988496662501429374152692537424334152175262379087629782733129837972793523316915003008658826879899918399206438601355198177151277916462514176 rfl
  have hInt115 : (9217989057522665240833569137951924093723991684757707595320702452214542069636971616446905578152027592514153892728225740468812929193353300818010229371571967571373969055595151 : Int) * 1099511627776 < ((1477825897895 : Int)+1) * 6858240992996211428461414229280556994738620592526180121122172790986845740467774139633125438221247512959882456871771852070945682262369574592420565745664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3679044629393587203172795722945642006241958091096805968429635366652693565205395052003342705091409540166359139956768843412118802362451175385981964390465822848722083537485823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P01LogY) * q11EdgeS003G039082P01LogP6) / ((1 : Rat) - (q11EdgeS003G039082P01LogY ^ 2))))) + ((q11EdgeS003G039082P01LogK : Rat) * L2.lo))) = N3.frac (1477825897895) 1099511627776 := root129_rdn_cert (1477825897895 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6858240992996211428461414229280556994738620592526180121122172790986845740467774139633125438221247512959882456871771852070945682262369574592420565745664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1477825897897 : Int)-1) * 6858240992996211428461414229280556994738620592526180121122172790986845740467774139633125438221247512959882456871771852070945682262369574592420565745664000000000000000000000 < (9217989057529171758725063088378471984818344272691089951073784738812577857605895402670814486175987838704722818211667509987426454930707047980367502485221548285690951300367729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3474947448636593574777525538625945953269451732372217298248843267361495528729732818967855193814732817655948598363808770716170386854135139075468370868096153141265620170440703 rfl
  have hInt119 : (9217989057529171758725063088378471984818344272691089951073784738812577857605895402670814486175987838704722818211667509987426454930707047980367502485221548285690951300367729 : Int) * 1099511627776 ≤ (1477825897897 : Int) * 6858240992996211428461414229280556994738620592526180121122172790986845740467774139633125438221247512959882456871771852070945682262369574592420565745664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3383293544359617853683888690654611041469168860153962822873329523625350211738041320665270244406514695303933858507963081354775295408234435516952194877567846858734379829559296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P01LogY) * q11EdgeS003G039082P01LogP6) / ((1 : Rat) - (q11EdgeS003G039082P01LogY ^ 2))))) + ((q11EdgeS003G039082P01LogUp - q11EdgeS003G039082P01LogDown) / q11EdgeS003G039082P01LogDown)) + ((q11EdgeS003G039082P01LogK : Rat) * L2.hi))) = N3.frac (1477825897897) 1099511627776 := root129_rup_cert (1477825897897 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G039082P01LogPositive.lo = N3.frac (1477825897895) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G039082P01LogPositive.hi = N3.frac (1477825897897) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1477825897895 : Int) * 1099511627776 = (1477825897895 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P01LogY) * q11EdgeS003G039082P01LogP6) / ((1 : Rat) - (q11EdgeS003G039082P01LogY ^ 2))))) + ((q11EdgeS003G039082P01LogK : Rat) * L2.lo))) = q11EdgeS003G039082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1477825897897 : Int) * 1099511627776 = (1477825897897 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G039082P01LogY * q11EdgeS003G039082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P01LogY) * q11EdgeS003G039082P01LogP6) / ((1 : Rat) - (q11EdgeS003G039082P01LogY ^ 2))))) + ((q11EdgeS003G039082P01LogUp - q11EdgeS003G039082P01LogDown) / q11EdgeS003G039082P01LogDown)) + ((q11EdgeS003G039082P01LogK : Rat) * L2.hi))) = q11EdgeS003G039082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G039082P01LogValue : QI := ⟨((1477825897895 : Rat) / 1099511627776), ((1477825897897 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082P01LogValue_exact : logI q11EdgeS003G039082P01LogArgument = q11EdgeS003G039082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082P01LogArgument q11EdgeS003G039082P01LogK q11EdgeS003G039082P01LogPositive q11EdgeS003G039082P01LogValue q11EdgeS003G039082P01LogK_exact q11EdgeS003G039082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P01LogArgument = N3.frac (26985786442169055318405385016118299660333489) (7037376715195571036534992131957925506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7037376715195571036534992131957925506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7037376715195571036534992131957925506249999 rfl
  have hInt7 : (0 : Int) * 7037376715195571036534992131957925506250000 < (26985786442169055318405385016118299660333489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26985786442169055318405385016118299660333488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P01LogPositive.lo = N3.frac (1477825897895) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G039082P01LogPositive.hi = N3.frac (1477825897897) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G039082P01LogValue.lo = N3.frac (1477825897895) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G039082P01LogValue.hi = N3.frac (1477825897897) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1477825897895 : Int) * 1099511627776 = (1477825897895 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G039082P01LogPositive.lo = q11EdgeS003G039082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1477825897897 : Int) * 1099511627776 = (1477825897897 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G039082P01LogPositive.hi = q11EdgeS003G039082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082P01AtanMagnitude : Rat := ((4998246581654637050183 : Rat) / 1415386007825000000000)
def q11EdgeS003G039082P01AtanReduced : Rat := ((1415386007825000000000 : Rat) / 4998246581654637050183)
def q11EdgeS003G039082P01AtanRatio : Rat := ((663297449645362949817 : Rat) / 21408372334443548200732)
def q11EdgeS003G039082P01AtanDown : Rat := ((34066263757 : Rat) / 1099511627776)
def q11EdgeS003G039082P01AtanUp : Rat := ((17033131879 : Rat) / 549755813888)
def q11EdgeS003G039082P01AtanIndex : Nat := 1
theorem q11EdgeS003G039082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082P01AtanArgument = q11EdgeS003G039082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082P01AtanArgument = N3.frac (4998246581654637050183) (1415386007825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1415386007825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1415386007824999999999 rfl
  have hInt5 : (0 : Int) * 1415386007825000000000 ≤ (4998246581654637050183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4998246581654637050183 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082P01AtanMagnitude = N3.frac (4998246581654637050183) (1415386007825000000000) := rfl
  have hInt8 : (1415386007825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1415386007825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4998246581654637050183 : Int) * 1415386007825000000000 = (4998246581654637050183 : Int) * 1415386007825000000000 := rfl
  have hBridge11 : q11EdgeS003G039082P01AtanArgument = q11EdgeS003G039082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082P01AtanMagnitude = q11EdgeS003G039082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G039082P01AtanMagnitude = N3.frac (4998246581654637050183) (1415386007825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1415386007825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1415386007824999999999 rfl
  have hInt5 : (1 : Int) * 1415386007825000000000 < (4998246581654637050183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3582860573829637050182 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1415386007825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4998246581654637050183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4998246581654637050183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1415386007825000000000 * (4998246581654637050183 : Int) = (1415386007825000000000 : Int) * 1 * (4998246581654637050183 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082P01AtanMagnitude) = N3.frac (1415386007825000000000) (4998246581654637050183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082P01AtanReduced = N3.frac (1415386007825000000000) (4998246581654637050183) := rfl
  have hInt14 : (4998246581654637050183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4998246581654637050183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1415386007825000000000 : Int) * 4998246581654637050183 = (1415386007825000000000 : Int) * 4998246581654637050183 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082P01AtanMagnitude) = q11EdgeS003G039082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082P01AtanIndex_exact : atIdx q11EdgeS003G039082P01AtanReduced = q11EdgeS003G039082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G039082P01AtanReduced = N3.frac (1415386007825000000000) (4998246581654637050183) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4998246581654637050183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4998246581654637050182 rfl
  have hInt12 : (1 : Int) * 4998246581654637050183 ≤ (1415386007825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6324841480945362949817 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4998246581654637050183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4998246581654637050182 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1415386007825000000000 : Int) * 8 < (3 : Int) * 4998246581654637050183 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3671651682363911150548 rfl
  have hBridge25 : q11EdgeS003G039082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G039082P01AtanIndex]
theorem q11EdgeS003G039082P01AtanRatio_exact : (q11EdgeS003G039082P01AtanReduced - (q11EdgeS003G039082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082P01AtanReduced * ((q11EdgeS003G039082P01AtanIndex : Rat) / 4)) = q11EdgeS003G039082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G039082P01AtanReduced = N3.frac (1415386007825000000000) (4998246581654637050183) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G039082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G039082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G039082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4998246581654637050183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19992986326618548200732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1415386007825000000000 : Int) * 4 - (1 : Int) * 4998246581654637050183) * (19992986326618548200732 : Int) = (663297449645362949817 : Int) * 4998246581654637050183 * 4 := rfl
  have hBridge16 : (q11EdgeS003G039082P01AtanReduced - ((q11EdgeS003G039082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (663297449645362949817) (19992986326618548200732) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4998246581654637050183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4998246581654637050183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1415386007825000000000 : Int) * (1 : Int) * (4998246581654637050183 : Int) = (353846501956250000000 : Int) * 4998246581654637050183 * 4 := rfl
  have hBridge22 : (q11EdgeS003G039082P01AtanReduced * ((q11EdgeS003G039082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (353846501956250000000) (4998246581654637050183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4998246581654637050183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4998246581654637050183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4998246581654637050183 + (353846501956250000000 : Int) * 1) * (4998246581654637050183 : Int) = (5352093083610887050183 : Int) * 1 * 4998246581654637050183 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082P01AtanReduced * ((q11EdgeS003G039082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5352093083610887050183) (4998246581654637050183) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19992986326618548200732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4998246581654637050183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21408372334443548200732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5352093083610887050183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (663297449645362949817 : Int) * 4998246581654637050183 * (21408372334443548200732 : Int) = (663297449645362949817 : Int) * 19992986326618548200732 * (5352093083610887050183 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P01AtanReduced - ((q11EdgeS003G039082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P01AtanReduced * ((q11EdgeS003G039082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (663297449645362949817) (21408372334443548200732) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082P01AtanRatio = N3.frac (663297449645362949817) (21408372334443548200732) := rfl
  have hInt35 : (21408372334443548200732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21408372334443548200732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (663297449645362949817 : Int) * 21408372334443548200732 = (663297449645362949817 : Int) * 21408372334443548200732 := rfl
  have hBridge38 : ((q11EdgeS003G039082P01AtanReduced - ((q11EdgeS003G039082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P01AtanReduced * ((q11EdgeS003G039082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082P01AtanDown_exact : rdn q11EdgeS003G039082P01AtanRatio = q11EdgeS003G039082P01AtanDown := by
  have hBridge1 : q11EdgeS003G039082P01AtanRatio = N3.frac (663297449645362949817) (21408372334443548200732) := rfl
  have hInt2 : 0 < (21408372334443548200732 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34066263757 : Int) * 21408372334443548200732 ≤ (663297449645362949817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6026682050531578846868 rfl
  have hInt4 : (663297449645362949817 : Int) * 1099511627776 < ((34066263757 : Int)+1) * 21408372334443548200732 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15381690283911969353863 rfl
  have hBridge5 : (rdn q11EdgeS003G039082P01AtanRatio) = N3.frac (34066263757) 1099511627776 := root129_rdn_cert (34066263757 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34066263757 : Int) * 1099511627776 = (34066263757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082P01AtanRatio) = q11EdgeS003G039082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082P01AtanUp_exact : rup q11EdgeS003G039082P01AtanRatio = q11EdgeS003G039082P01AtanUp := by
  have hBridge1 : q11EdgeS003G039082P01AtanRatio = N3.frac (663297449645362949817) (21408372334443548200732) := rfl
  have hInt2 : 0 < (21408372334443548200732 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34066263758 : Int)-1) * 21408372334443548200732 < (663297449645362949817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6026682050531578846867 rfl
  have hInt4 : (663297449645362949817 : Int) * 1099511627776 ≤ (34066263758 : Int) * 21408372334443548200732 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15381690283911969353864 rfl
  have hBridge5 : (rup q11EdgeS003G039082P01AtanRatio) = N3.frac (34066263758) 1099511627776 := root129_rup_cert (34066263758 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P01AtanUp = N3.frac (17033131879) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34066263758 : Int) * 549755813888 = (17033131879 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082P01AtanRatio) = q11EdgeS003G039082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082P01AtanH0 : Rat := ((8944634421038512701397909443721595560571503901883176397445615547360607159355219255743034878241868683964791259283675515999533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G039082P01AtanH1 : Rat := ((2465645042209000910013867335476714197627345879997787644659840323412647757876947874436490082983858843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G039082P01AtanH2 : Rat := ((1223586078809193528279278535764209760133512352319272630230882868789530389213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G039082P01AtanH3 : Rat := ((144580718184060076021008799734943017969441252113839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G039082P01AtanH4 : Rat := ((13287739422823667495972495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G039082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P01AtanP1 : Rat := ((1160510326361491755049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G039082P01AtanP2 : Rat := ((1346784217591656105127130560916406216992401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G039082P01AtanP3 : Rat := ((1562956991895799151930478624154523511361313513191123763786382649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G039082P01AtanP4 : Rat := ((1813827728753969297903881382615352068824780196875971652463461264291443547314091744801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G039082P01AtanP5 : Rat := ((2104965809459792252728238383428609359907360400205380876197484874537424606878015396505194610003516111250249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G039082P01AtanP6 : Rat := ((2442834558515965175885681543796112697660396743352177234713314965119625926544592683204115319885329764028744865687974044648257201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G039082P01AtanH6_exact : hsum (-q11EdgeS003G039082P01AtanDown ^ 2) 6 0 = q11EdgeS003G039082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34066263757 : Int) * (34066263757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1160510326361491755049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01AtanDown ^ 2) = (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) := pow_two q11EdgeS003G039082P01AtanDown
  have hBridge8 : (q11EdgeS003G039082P01AtanDown ^ 2) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P01AtanDown ^ 2)) = N3.frac (-1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082P01AtanH5_exact : hsum (-q11EdgeS003G039082P01AtanDown ^ 2) 5 1 = q11EdgeS003G039082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34066263757 : Int) * (34066263757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1160510326361491755049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01AtanDown ^ 2) = (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) := pow_two q11EdgeS003G039082P01AtanDown
  have hBridge8 : (q11EdgeS003G039082P01AtanDown ^ 2) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P01AtanDown ^ 2)) = N3.frac (-1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1160510326361491755049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH6)) = q11EdgeS003G039082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P01AtanDown ^ 2) 5 0 q11EdgeS003G039082P01AtanH6 q11EdgeS003G039082P01AtanH5 q11EdgeS003G039082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b3dcfbfe49dd3359 : q11EdgeS003G039082P01AtanH4 = N3.frac (13287739422823667495972495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P01AtanH4_exact : hsum (-q11EdgeS003G039082P01AtanDown ^ 2) 4 2 = q11EdgeS003G039082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34066263757 : Int) * (34066263757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1160510326361491755049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01AtanDown ^ 2) = (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) := pow_two q11EdgeS003G039082P01AtanDown
  have hBridge8 : (q11EdgeS003G039082P01AtanDown ^ 2) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P01AtanDown ^ 2)) = N3.frac (-1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P01AtanH4 = N3.frac (13287739422823667495972495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b3dcfbfe49dd3359
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1160510326361491755049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1160510326361491755049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH5) = N3.frac (-1160510326361491755049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1160510326361491755049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287739422823667495972495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH5)) = N3.frac (13287739422823667495972495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287739422823667495972495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287739422823667495972495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH5)) = q11EdgeS003G039082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P01AtanDown ^ 2) 4 1 q11EdgeS003G039082P01AtanH5 q11EdgeS003G039082P01AtanH4 q11EdgeS003G039082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_30ddd0b4225feb7f : q11EdgeS003G039082P01AtanH3 = N3.frac (144580718184060076021008799734943017969441252113839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P01AtanH3_exact : hsum (-q11EdgeS003G039082P01AtanDown ^ 2) 3 3 = q11EdgeS003G039082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34066263757 : Int) * (34066263757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1160510326361491755049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01AtanDown ^ 2) = (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) := pow_two q11EdgeS003G039082P01AtanDown
  have hBridge8 : (q11EdgeS003G039082P01AtanDown ^ 2) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P01AtanDown ^ 2)) = N3.frac (-1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P01AtanH3 = N3.frac (144580718184060076021008799734943017969441252113839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30ddd0b4225feb7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P01AtanH4 = N3.frac (13287739422823667495972495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b3dcfbfe49dd3359
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1160510326361491755049 : Int) * (13287739422823667495972495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-15420558814187554450856957709857282356581377255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH4) = N3.frac (-15420558814187554450856957709857282356581377255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-15420558814187554450856957709857282356581377255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144580718184060076021008799734943017969441252113839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH4)) = N3.frac (144580718184060076021008799734943017969441252113839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144580718184060076021008799734943017969441252113839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144580718184060076021008799734943017969441252113839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH4)) = q11EdgeS003G039082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P01AtanDown ^ 2) 3 2 q11EdgeS003G039082P01AtanH4 q11EdgeS003G039082P01AtanH3 q11EdgeS003G039082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ae593ecb89a57452 : q11EdgeS003G039082P01AtanH2 = N3.frac (1223586078809193528279278535764209760133512352319272630230882868789530389213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P01AtanH2_exact : hsum (-q11EdgeS003G039082P01AtanDown ^ 2) 2 4 = q11EdgeS003G039082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34066263757 : Int) * (34066263757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1160510326361491755049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01AtanDown ^ 2) = (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) := pow_two q11EdgeS003G039082P01AtanDown
  have hBridge8 : (q11EdgeS003G039082P01AtanDown ^ 2) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P01AtanDown ^ 2)) = N3.frac (-1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P01AtanH2 = N3.frac (1223586078809193528279278535764209760133512352319272630230882868789530389213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ae593ecb89a57452
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P01AtanH3 = N3.frac (144580718184060076021008799734943017969441252113839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30ddd0b4225feb7f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1160510326361491755049 : Int) * (144580718184060076021008799734943017969441252113839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-167787416445362424389326450126554266986797643106261549478045741251023111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH3) = N3.frac (-167787416445362424389326450126554266986797643106261549478045741251023111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-167787416445362424389326450126554266986797643106261549478045741251023111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223586078809193528279278535764209760133512352319272630230882868789530389213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH3)) = N3.frac (1223586078809193528279278535764209760133512352319272630230882868789530389213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223586078809193528279278535764209760133512352319272630230882868789530389213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223586078809193528279278535764209760133512352319272630230882868789530389213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH3)) = q11EdgeS003G039082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P01AtanDown ^ 2) 2 3 q11EdgeS003G039082P01AtanH3 q11EdgeS003G039082P01AtanH2 q11EdgeS003G039082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0050aafed541e6da : q11EdgeS003G039082P01AtanH1 = N3.frac (2465645042209000910013867335476714197627345879997787644659840323412647757876947874436490082983858843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P01AtanH1_exact : hsum (-q11EdgeS003G039082P01AtanDown ^ 2) 1 5 = q11EdgeS003G039082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34066263757 : Int) * (34066263757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1160510326361491755049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01AtanDown ^ 2) = (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) := pow_two q11EdgeS003G039082P01AtanDown
  have hBridge8 : (q11EdgeS003G039082P01AtanDown ^ 2) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P01AtanDown ^ 2)) = N3.frac (-1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P01AtanH1 = N3.frac (2465645042209000910013867335476714197627345879997787644659840323412647757876947874436490082983858843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0050aafed541e6da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P01AtanH2 = N3.frac (1223586078809193528279278535764209760133512352319272630230882868789530389213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ae593ecb89a57452
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1160510326361491755049 : Int) * (1223586078809193528279278535764209760133512352319272630230882868789530389213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1419984279650235152382735149118494738777843324146304628992733622016025399691960840031127427886437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH2) = N3.frac (-1419984279650235152382735149118494738777843324146304628992733622016025399691960840031127427886437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1419984279650235152382735149118494738777843324146304628992733622016025399691960840031127427886437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465645042209000910013867335476714197627345879997787644659840323412647757876947874436490082983858843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH2)) = N3.frac (2465645042209000910013867335476714197627345879997787644659840323412647757876947874436490082983858843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465645042209000910013867335476714197627345879997787644659840323412647757876947874436490082983858843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465645042209000910013867335476714197627345879997787644659840323412647757876947874436490082983858843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH2)) = q11EdgeS003G039082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P01AtanDown ^ 2) 1 4 q11EdgeS003G039082P01AtanH2 q11EdgeS003G039082P01AtanH1 q11EdgeS003G039082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0b74af2c070505a5 : q11EdgeS003G039082P01AtanH0 = N3.frac (8944634421038512701397909443721595560571503901883176397445615547360607159355219255743034878241868683964791259283675515999533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P01AtanH0_exact : hsum (-q11EdgeS003G039082P01AtanDown ^ 2) 0 6 = q11EdgeS003G039082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34066263757 : Int) * (34066263757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1160510326361491755049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P01AtanDown ^ 2) = (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) := pow_two q11EdgeS003G039082P01AtanDown
  have hBridge8 : (q11EdgeS003G039082P01AtanDown ^ 2) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P01AtanDown ^ 2)) = N3.frac (-1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P01AtanH0 = N3.frac (8944634421038512701397909443721595560571503901883176397445615547360607159355219255743034878241868683964791259283675515999533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b74af2c070505a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P01AtanH1 = N3.frac (2465645042209000910013867335476714197627345879997787644659840323412647757876947874436490082983858843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0050aafed541e6da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1160510326361491755049 : Int) * (2465645042209000910013867335476714197627345879997787644659840323412647757876947874436490082983858843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2861406532625561759850487268840583980926670270083074512619123052736850933135483648686270873808901960613231601894548548307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH1) = N3.frac (-2861406532625561759850487268840583980926670270083074512619123052736850933135483648686270873808901960613231601894548548307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2861406532625561759850487268840583980926670270083074512619123052736850933135483648686270873808901960613231601894548548307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944634421038512701397909443721595560571503901883176397445615547360607159355219255743034878241868683964791259283675515999533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH1)) = N3.frac (8944634421038512701397909443721595560571503901883176397445615547360607159355219255743034878241868683964791259283675515999533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944634421038512701397909443721595560571503901883176397445615547360607159355219255743034878241868683964791259283675515999533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944634421038512701397909443721595560571503901883176397445615547360607159355219255743034878241868683964791259283675515999533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P01AtanDown ^ 2)) * q11EdgeS003G039082P01AtanH1)) = q11EdgeS003G039082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P01AtanDown ^ 2) 0 5 q11EdgeS003G039082P01AtanH1 q11EdgeS003G039082P01AtanH0 q11EdgeS003G039082P01AtanH1_exact hBridge33
theorem q11EdgeS003G039082P01AtanP0_exact : (q11EdgeS003G039082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G039082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7f8e88d2eb5e50c7 : q11EdgeS003G039082P01AtanP1 = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P01AtanP1_exact : (q11EdgeS003G039082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G039082P01AtanP1 = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f8e88d2eb5e50c7
  have hBridge2 : q11EdgeS003G039082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34066263757 : Int) * (34066263757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1160510326361491755049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P01AtanDown ^ 2) = (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) := pow_two q11EdgeS003G039082P01AtanDown
  have hBridge10 : (q11EdgeS003G039082P01AtanDown ^ 2) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1160510326361491755049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1160510326361491755049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P01AtanP0 * (q11EdgeS003G039082P01AtanDown ^ 2)) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1160510326361491755049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1160510326361491755049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P01AtanP0 * (q11EdgeS003G039082P01AtanDown ^ 2)) = q11EdgeS003G039082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P01AtanDown ^ 2) 0 q11EdgeS003G039082P01AtanP0 q11EdgeS003G039082P01AtanP1 q11EdgeS003G039082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d6240dce51d33867 : q11EdgeS003G039082P01AtanP2 = N3.frac (1346784217591656105127130560916406216992401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P01AtanP2_exact : (q11EdgeS003G039082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G039082P01AtanP2 = N3.frac (1346784217591656105127130560916406216992401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6240dce51d33867
  have hBridge2 : q11EdgeS003G039082P01AtanP1 = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f8e88d2eb5e50c7
  have hBridge3 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34066263757 : Int) * (34066263757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1160510326361491755049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P01AtanDown ^ 2) = (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) := pow_two q11EdgeS003G039082P01AtanDown
  have hBridge10 : (q11EdgeS003G039082P01AtanDown ^ 2) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1160510326361491755049 : Int) * (1160510326361491755049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1346784217591656105127130560916406216992401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P01AtanP1 * (q11EdgeS003G039082P01AtanDown ^ 2)) = N3.frac (1346784217591656105127130560916406216992401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1346784217591656105127130560916406216992401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1346784217591656105127130560916406216992401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P01AtanP1 * (q11EdgeS003G039082P01AtanDown ^ 2)) = q11EdgeS003G039082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P01AtanDown ^ 2) 1 q11EdgeS003G039082P01AtanP1 q11EdgeS003G039082P01AtanP2 q11EdgeS003G039082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_14dffa9d190289dc : q11EdgeS003G039082P01AtanP3 = N3.frac (1562956991895799151930478624154523511361313513191123763786382649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P01AtanP3_exact : (q11EdgeS003G039082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G039082P01AtanP3 = N3.frac (1562956991895799151930478624154523511361313513191123763786382649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_14dffa9d190289dc
  have hBridge2 : q11EdgeS003G039082P01AtanP2 = N3.frac (1346784217591656105127130560916406216992401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6240dce51d33867
  have hBridge3 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34066263757 : Int) * (34066263757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1160510326361491755049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P01AtanDown ^ 2) = (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) := pow_two q11EdgeS003G039082P01AtanDown
  have hBridge10 : (q11EdgeS003G039082P01AtanDown ^ 2) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1346784217591656105127130560916406216992401 : Int) * (1160510326361491755049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1562956991895799151930478624154523511361313513191123763786382649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P01AtanP2 * (q11EdgeS003G039082P01AtanDown ^ 2)) = N3.frac (1562956991895799151930478624154523511361313513191123763786382649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1562956991895799151930478624154523511361313513191123763786382649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1562956991895799151930478624154523511361313513191123763786382649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P01AtanP2 * (q11EdgeS003G039082P01AtanDown ^ 2)) = q11EdgeS003G039082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P01AtanDown ^ 2) 2 q11EdgeS003G039082P01AtanP2 q11EdgeS003G039082P01AtanP3 q11EdgeS003G039082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a5072135399af897 : q11EdgeS003G039082P01AtanP4 = N3.frac (1813827728753969297903881382615352068824780196875971652463461264291443547314091744801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P01AtanP4_exact : (q11EdgeS003G039082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G039082P01AtanP4 = N3.frac (1813827728753969297903881382615352068824780196875971652463461264291443547314091744801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a5072135399af897
  have hBridge2 : q11EdgeS003G039082P01AtanP3 = N3.frac (1562956991895799151930478624154523511361313513191123763786382649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_14dffa9d190289dc
  have hBridge3 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34066263757 : Int) * (34066263757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1160510326361491755049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P01AtanDown ^ 2) = (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) := pow_two q11EdgeS003G039082P01AtanDown
  have hBridge10 : (q11EdgeS003G039082P01AtanDown ^ 2) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1562956991895799151930478624154523511361313513191123763786382649 : Int) * (1160510326361491755049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1813827728753969297903881382615352068824780196875971652463461264291443547314091744801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P01AtanP3 * (q11EdgeS003G039082P01AtanDown ^ 2)) = N3.frac (1813827728753969297903881382615352068824780196875971652463461264291443547314091744801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1813827728753969297903881382615352068824780196875971652463461264291443547314091744801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1813827728753969297903881382615352068824780196875971652463461264291443547314091744801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P01AtanP3 * (q11EdgeS003G039082P01AtanDown ^ 2)) = q11EdgeS003G039082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P01AtanDown ^ 2) 3 q11EdgeS003G039082P01AtanP3 q11EdgeS003G039082P01AtanP4 q11EdgeS003G039082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_61ba23309a8a1436 : q11EdgeS003G039082P01AtanP5 = N3.frac (2104965809459792252728238383428609359907360400205380876197484874537424606878015396505194610003516111250249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P01AtanP5_exact : (q11EdgeS003G039082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G039082P01AtanP5 = N3.frac (2104965809459792252728238383428609359907360400205380876197484874537424606878015396505194610003516111250249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_61ba23309a8a1436
  have hBridge2 : q11EdgeS003G039082P01AtanP4 = N3.frac (1813827728753969297903881382615352068824780196875971652463461264291443547314091744801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a5072135399af897
  have hBridge3 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34066263757 : Int) * (34066263757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1160510326361491755049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P01AtanDown ^ 2) = (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) := pow_two q11EdgeS003G039082P01AtanDown
  have hBridge10 : (q11EdgeS003G039082P01AtanDown ^ 2) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1813827728753969297903881382615352068824780196875971652463461264291443547314091744801 : Int) * (1160510326361491755049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2104965809459792252728238383428609359907360400205380876197484874537424606878015396505194610003516111250249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P01AtanP4 * (q11EdgeS003G039082P01AtanDown ^ 2)) = N3.frac (2104965809459792252728238383428609359907360400205380876197484874537424606878015396505194610003516111250249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2104965809459792252728238383428609359907360400205380876197484874537424606878015396505194610003516111250249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2104965809459792252728238383428609359907360400205380876197484874537424606878015396505194610003516111250249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P01AtanP4 * (q11EdgeS003G039082P01AtanDown ^ 2)) = q11EdgeS003G039082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P01AtanDown ^ 2) 4 q11EdgeS003G039082P01AtanP4 q11EdgeS003G039082P01AtanP5 q11EdgeS003G039082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3fdd0ce4356529fa : q11EdgeS003G039082P01AtanP6 = N3.frac (2442834558515965175885681543796112697660396743352177234713314965119625926544592683204115319885329764028744865687974044648257201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P01AtanP6_exact : (q11EdgeS003G039082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G039082P01AtanP6 = N3.frac (2442834558515965175885681543796112697660396743352177234713314965119625926544592683204115319885329764028744865687974044648257201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3fdd0ce4356529fa
  have hBridge2 : q11EdgeS003G039082P01AtanP5 = N3.frac (2104965809459792252728238383428609359907360400205380876197484874537424606878015396505194610003516111250249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_61ba23309a8a1436
  have hBridge3 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34066263757 : Int) * (34066263757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1160510326361491755049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P01AtanDown ^ 2) = (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanDown) := pow_two q11EdgeS003G039082P01AtanDown
  have hBridge10 : (q11EdgeS003G039082P01AtanDown ^ 2) = N3.frac (1160510326361491755049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2104965809459792252728238383428609359907360400205380876197484874537424606878015396505194610003516111250249 : Int) * (1160510326361491755049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2442834558515965175885681543796112697660396743352177234713314965119625926544592683204115319885329764028744865687974044648257201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P01AtanP5 * (q11EdgeS003G039082P01AtanDown ^ 2)) = N3.frac (2442834558515965175885681543796112697660396743352177234713314965119625926544592683204115319885329764028744865687974044648257201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2442834558515965175885681543796112697660396743352177234713314965119625926544592683204115319885329764028744865687974044648257201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2442834558515965175885681543796112697660396743352177234713314965119625926544592683204115319885329764028744865687974044648257201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P01AtanP5 * (q11EdgeS003G039082P01AtanDown ^ 2)) = q11EdgeS003G039082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P01AtanDown ^ 2) 5 q11EdgeS003G039082P01AtanP5 q11EdgeS003G039082P01AtanP6 q11EdgeS003G039082P01AtanP5_exact hBridge19
def q11EdgeS003G039082P01AtanSeries : QI := ⟨((4788837552581741155160100317156655256774167928580565058172077733158365463546609308719314054871400210017039318181576769224463368476295595571319972427002428514523 : Rat) / (45045 * 2 ^ 520)), ((4788837552722360319185786634668117578817840373029121344283706753495848993497360137993802790094665560068909006963023603539564878927230466696739848249133379100453 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G039082P01AtanShifted : QI := ⟨((4068906584346397103774994437985626808572030246813397799788987454969115449067920743678813517966394873399235485758767660728810005031474070349831701805353204343242906732954065899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4068906584359807592317065888039036922541359333683894324941530592846812318166290765097718921858855960332345759863366855707910596957816474369731264237792835500781072502948160533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G039082P01AtanPositive : QI := ⟨((19092466394100689337655902739826361534388073480248032232946251733825804836018410887510887025841031391154331066134486238702318618501915621037372507740822108642703847229197851627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19092466394114099826271699129846112503624774632065328360004594192185506631837918338767737603163016760749799790893495610060850055771520996756577165833816443565285604761823667221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G039082P01AtanValue : QI := ⟨((177962071017 : Rat) / 137438953472), ((711848284069 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c0493c622449769d : q11EdgeS003G039082P01AtanSeries.lo = N3.frac (4788837552581741155160100317156655256774167928580565058172077733158365463546609308719314054871400210017039318181576769224463368476295595571319972427002428514523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9703cdb13e503325 : q11EdgeS003G039082P01AtanSeries.hi = N3.frac (4788837552722360319185786634668117578817840373029121344283706753495848993497360137993802790094665560068909006963023603539564878927230466696739848249133379100453) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P01AtanSeries_exact : atser q11EdgeS003G039082P01AtanRatio = q11EdgeS003G039082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082P01AtanRatio q11EdgeS003G039082P01AtanDown q11EdgeS003G039082P01AtanUp q11EdgeS003G039082P01AtanH0 q11EdgeS003G039082P01AtanP6 q11EdgeS003G039082P01AtanSeries
    q11EdgeS003G039082P01AtanDown_exact q11EdgeS003G039082P01AtanUp_exact q11EdgeS003G039082P01AtanH0_exact q11EdgeS003G039082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P01AtanDown = N3.frac (34066263757) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082P01AtanUp = N3.frac (17033131879) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G039082P01AtanH0 = N3.frac (8944634421038512701397909443721595560571503901883176397445615547360607159355219255743034878241868683964791259283675515999533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b74af2c070505a5
  have hBridge7 : q11EdgeS003G039082P01AtanP6 = N3.frac (2442834558515965175885681543796112697660396743352177234713314965119625926544592683204115319885329764028744865687974044648257201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3fdd0ce4356529fa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34066263757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34066263757 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G039082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34066263757 : Int) * (8944634421038512701397909443721595560571503901883176397445615547360607159355219255743034878241868683964791259283675515999533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (304710275397038963540815765718221022043309121579706936156339400299606368682257429220707463177837879028503055540205865012443164666825481 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanH0) = N3.frac (304710275397038963540815765718221022043309121579706936156339400299606368682257429220707463177837879028503055540205865012443164666825481) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34066263757 : Int) * (2442834558515965175885681543796112697660396743352177234713314965119625926544592683204115319885329764028744865687974044648257201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (83218246385119520177148523550665322189795872272299106017954683881580431870843601968163736355058070736325793524186063067957624099640564157 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanP6) = N3.frac (83218246385119520177148523550665322189795872272299106017954683881580431870843601968163736355058070736325793524186063067957624099640564157) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (83218246385119520177148523550665322189795872272299106017954683881580431870843601968163736355058070736325793524186063067957624099640564157 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (83218246385119520177148523550665322189795872272299106017954683881580431870843601968163736355058070736325793524186063067957624099640564157 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanP6) / (13 : Rat)) = N3.frac (83218246385119520177148523550665322189795872272299106017954683881580431870843601968163736355058070736325793524186063067957624099640564157) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((304710275397038963540815765718221022043309121579706936156339400299606368682257429220707463177837879028503055540205865012443164666825481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (83218246385119520177148523550665322189795872272299106017954683881580431870843601968163736355058070736325793524186063067957624099640564157 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4788837552581741155160100317156655256774167928580565058172077733158365463546609308719314054871400210017039318181576769224463368476295595571319972427002428514523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanH0) - ((q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanP6) / (13 : Rat))) = N3.frac (4788837552581741155160100317156655256774167928580565058172077733158365463546609308719314054871400210017039318181576769224463368476295595571319972427002428514523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((304710275397038963540815765718221022043309121579706936156339400299606368682257429220707463177837879028503055540205865012443164666825481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (83218246385119520177148523550665322189795872272299106017954683881580431870843601968163736355058070736325793524186063067957624099640564157 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4788837552581741155736802764605533531601807196786675740947363128005398268251035268018666447736346371656414011122129199427201117598905012632266307437511538122533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanH0) + ((q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanP6) / (13 : Rat))) = N3.frac (4788837552581741155736802764605533531601807196786675740947363128005398268251035268018666447736346371656414011122129199427201117598905012632266307437511538122533) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17033131879 : Int) * 1099511627776 - (34066263757 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G039082P01AtanUp - q11EdgeS003G039082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4788837552581741155736802764605533531601807196786675740947363128005398268251035268018666447736346371656414011122129199427201117598905012632266307437511538122533 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4788837552722360319185786634668117578817840373029121344283706753495848993497360137993802790094665560068909006963023603539564878927230466696739848249133379100453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanH0) + ((q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P01AtanUp - q11EdgeS003G039082P01AtanDown)) = N3.frac (4788837552722360319185786634668117578817840373029121344283706753495848993497360137993802790094665560068909006963023603539564878927230466696739848249133379100453) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G039082P01AtanSeries.lo = N3.frac (4788837552581741155160100317156655256774167928580565058172077733158365463546609308719314054871400210017039318181576769224463368476295595571319972427002428514523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0493c622449769d
  have hBridge52 : q11EdgeS003G039082P01AtanSeries.hi = N3.frac (4788837552722360319185786634668117578817840373029121344283706753495848993497360137993802790094665560068909006963023603539564878927230466696739848249133379100453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9703cdb13e503325
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4788837552581741155160100317156655256774167928580565058172077733158365463546609308719314054871400210017039318181576769224463368476295595571319972427002428514523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4788837552581741155160100317156655256774167928580565058172077733158365463546609308719314054871400210017039318181576769224463368476295595571319972427002428514523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanH0) - ((q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanP6) / (13 : Rat))) = q11EdgeS003G039082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4788837552722360319185786634668117578817840373029121344283706753495848993497360137993802790094665560068909006963023603539564878927230466696739848249133379100453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4788837552722360319185786634668117578817840373029121344283706753495848993497360137993802790094665560068909006963023603539564878927230466696739848249133379100453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanH0) + ((q11EdgeS003G039082P01AtanDown * q11EdgeS003G039082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P01AtanUp - q11EdgeS003G039082P01AtanDown)) = q11EdgeS003G039082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_73c8f56d229a4b3f : q11EdgeS003G039082P01AtanShifted.lo = N3.frac (4068906584346397103774994437985626808572030246813397799788987454969115449067920743678813517966394873399235485758767660728810005031474070349831701805353204343242906732954065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82dbbafb47c1c3fa : q11EdgeS003G039082P01AtanShifted.hi = N3.frac (4068906584359807592317065888039036922541359333683894324941530592846812318166290765097718921858855960332345759863366855707910596957816474369731264237792835500781072502948160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P01AtanShifted_exact : atanS q11EdgeS003G039082P01AtanReduced = q11EdgeS003G039082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082P01AtanReduced q11EdgeS003G039082P01AtanRatio q11EdgeS003G039082P01AtanIndex q11EdgeS003G039082P01AtanSeries q11EdgeS003G039082P01AtanShifted
    q11EdgeS003G039082P01AtanIndex_exact q11EdgeS003G039082P01AtanRatio_exact q11EdgeS003G039082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G039082P01AtanSeries.lo = N3.frac (4788837552581741155160100317156655256774167928580565058172077733158365463546609308719314054871400210017039318181576769224463368476295595571319972427002428514523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0493c622449769d
  have hBridge9 : q11EdgeS003G039082P01AtanSeries.hi = N3.frac (4788837552722360319185786634668117578817840373029121344283706753495848993497360137993802790094665560068909006963023603539564878927230466696739848249133379100453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9703cdb13e503325
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4788837552581741155160100317156655256774167928580565058172077733158365463546609308719314054871400210017039318181576769224463368476295595571319972427002428514523 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4068906584346397103774994437985626808572030246813397799788987454969115449067920743678813517966394873399235485758767660728810005031474070349831701805353204343242906732954065899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G039082P01AtanSeries.lo) = N3.frac (4068906584346397103774994437985626808572030246813397799788987454969115449067920743678813517966394873399235485758767660728810005031474070349831701805353204343242906732954065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4788837552722360319185786634668117578817840373029121344283706753495848993497360137993802790094665560068909006963023603539564878927230466696739848249133379100453 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4068906584359807592317065888039036922541359333683894324941530592846812318166290765097718921858855960332345759863366855707910596957816474369731264237792835500781072502948160533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G039082P01AtanSeries.hi) = N3.frac (4068906584359807592317065888039036922541359333683894324941530592846812318166290765097718921858855960332345759863366855707910596957816474369731264237792835500781072502948160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G039082P01AtanShifted.lo = N3.frac (4068906584346397103774994437985626808572030246813397799788987454969115449067920743678813517966394873399235485758767660728810005031474070349831701805353204343242906732954065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73c8f56d229a4b3f
  have hBridge21 : q11EdgeS003G039082P01AtanShifted.hi = N3.frac (4068906584359807592317065888039036922541359333683894324941530592846812318166290765097718921858855960332345759863366855707910596957816474369731264237792835500781072502948160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82dbbafb47c1c3fa
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4068906584346397103774994437985626808572030246813397799788987454969115449067920743678813517966394873399235485758767660728810005031474070349831701805353204343242906732954065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4068906584346397103774994437985626808572030246813397799788987454969115449067920743678813517966394873399235485758767660728810005031474070349831701805353204343242906732954065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G039082P01AtanSeries.lo) = q11EdgeS003G039082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4068906584359807592317065888039036922541359333683894324941530592846812318166290765097718921858855960332345759863366855707910596957816474369731264237792835500781072502948160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4068906584359807592317065888039036922541359333683894324941530592846812318166290765097718921858855960332345759863366855707910596957816474369731264237792835500781072502948160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G039082P01AtanSeries.hi) = q11EdgeS003G039082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G039082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a38d0a016a038baa : q11EdgeS003G039082P01AtanPositive.lo = N3.frac (19092466394100689337655902739826361534388073480248032232946251733825804836018410887510887025841031391154331066134486238702318618501915621037372507740822108642703847229197851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a26b78be41b768a : q11EdgeS003G039082P01AtanPositive.hi = N3.frac (19092466394114099826271699129846112503624774632065328360004594192185506631837918338767737603163016760749799790893495610060850055771520996756577165833816443565285604761823667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P01AtanPositive_exact : atanP q11EdgeS003G039082P01AtanMagnitude = q11EdgeS003G039082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082P01AtanMagnitude q11EdgeS003G039082P01AtanReduced q11EdgeS003G039082P01AtanShifted q11EdgeS003G039082P01AtanPositive
    q11EdgeS003G039082P01AtanReduced_exact q11EdgeS003G039082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P01AtanMagnitude = N3.frac (4998246581654637050183) (1415386007825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1415386007825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1415386007824999999999 rfl
  have hInt7 : (1 : Int) * 1415386007825000000000 < (4998246581654637050183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3582860573829637050182 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082P01AtanShifted.lo = N3.frac (4068906584346397103774994437985626808572030246813397799788987454969115449067920743678813517966394873399235485758767660728810005031474070349831701805353204343242906732954065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73c8f56d229a4b3f
  have hBridge24 : q11EdgeS003G039082P01AtanShifted.hi = N3.frac (4068906584359807592317065888039036922541359333683894324941530592846812318166290765097718921858855960332345759863366855707910596957816474369731264237792835500781072502948160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82dbbafb47c1c3fa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4068906584359807592317065888039036922541359333683894324941530592846812318166290765097718921858855960332345759863366855707910596957816474369731264237792835500781072502948160533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19092466394100689337655902739826361534388073480248032232946251733825804836018410887510887025841031391154331066134486238702318618501915621037372507740822108642703847229197851627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P01AtanShifted.hi) = N3.frac (19092466394100689337655902739826361534388073480248032232946251733825804836018410887510887025841031391154331066134486238702318618501915621037372507740822108642703847229197851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4068906584346397103774994437985626808572030246813397799788987454969115449067920743678813517966394873399235485758767660728810005031474070349831701805353204343242906732954065899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19092466394114099826271699129846112503624774632065328360004594192185506631837918338767737603163016760749799790893495610060850055771520996756577165833816443565285604761823667221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P01AtanShifted.lo) = N3.frac (19092466394114099826271699129846112503624774632065328360004594192185506631837918338767737603163016760749799790893495610060850055771520996756577165833816443565285604761823667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082P01AtanPositive.lo = N3.frac (19092466394100689337655902739826361534388073480248032232946251733825804836018410887510887025841031391154331066134486238702318618501915621037372507740822108642703847229197851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a38d0a016a038baa
  have hBridge46 : q11EdgeS003G039082P01AtanPositive.hi = N3.frac (19092466394114099826271699129846112503624774632065328360004594192185506631837918338767737603163016760749799790893495610060850055771520996756577165833816443565285604761823667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a26b78be41b768a
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19092466394100689337655902739826361534388073480248032232946251733825804836018410887510887025841031391154331066134486238702318618501915621037372507740822108642703847229197851627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19092466394100689337655902739826361534388073480248032232946251733825804836018410887510887025841031391154331066134486238702318618501915621037372507740822108642703847229197851627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P01AtanShifted.hi) = q11EdgeS003G039082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19092466394114099826271699129846112503624774632065328360004594192185506631837918338767737603163016760749799790893495610060850055771520996756577165833816443565285604761823667221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19092466394114099826271699129846112503624774632065328360004594192185506631837918338767737603163016760749799790893495610060850055771520996756577165833816443565285604761823667221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P01AtanShifted.lo) = q11EdgeS003G039082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082P01AtanValue_exact : atanI q11EdgeS003G039082P01AtanArgument = q11EdgeS003G039082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082P01AtanArgument q11EdgeS003G039082P01AtanMagnitude q11EdgeS003G039082P01AtanPositive q11EdgeS003G039082P01AtanValue
    q11EdgeS003G039082P01AtanMagnitude_exact q11EdgeS003G039082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P01AtanArgument = N3.frac (4998246581654637050183) (1415386007825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1415386007825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1415386007824999999999 rfl
  have hInt7 : (0 : Int) * 1415386007825000000000 ≤ (4998246581654637050183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4998246581654637050183 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P01AtanPositive.lo = N3.frac (19092466394100689337655902739826361534388073480248032232946251733825804836018410887510887025841031391154331066134486238702318618501915621037372507740822108642703847229197851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a38d0a016a038baa
  have hBridge10 : q11EdgeS003G039082P01AtanPositive.hi = N3.frac (19092466394114099826271699129846112503624774632065328360004594192185506631837918338767737603163016760749799790893495610060850055771520996756577165833816443565285604761823667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a26b78be41b768a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1423696568136 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19092466394100689337655902739826361534388073480248032232946251733825804836018410887510887025841031391154331066134486238702318618501915621037372507740822108642703847229197851627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13805457736791401602361664307004127117965801162144870037066946936084772536509937791737507364783458928960533151946668544649247784067460736626425317472158940872957197164899991552 rfl
  have hInt13 : (19092466394100689337655902739826361534388073480248032232946251733825804836018410887510887025841031391154331066134486238702318618501915621037372507740822108642703847229197851627 : Int) * 1099511627776 < ((1423696568136 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 939530256476769451112748682355793263194062934256115307160539031504262149394918740734182766098576346925635916705925795211771348043480016382293035054185251127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G039082P01AtanPositive.lo) = N3.frac (1423696568136) 1099511627776 := root129_rdn_cert (1423696568136 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1423696568138 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19092466394114099826271699129846112503624774632065328360004594192185506631837918338767737603163016760749799790893495610060850055771520996756577165833816443565285604761823667221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13805457910749036406088200293243190411895302278682519604368681411952767476585836601767301829872219846551671306951447301960868278139300307527440137620205914013317128443444330495 rfl
  have hInt17 : (19092466394114099826271699129846112503624774632065328360004594192185506631837918338767737603163016760749799790893495610060850055771520996756577165833816443565285604761823667221 : Int) * 1099511627776 ≤ (1423696568138 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 939530082519134647386212696116729969264561817718465739858804555636267209319019930704388301009815429334497761701147037900150853971640445481278214906138277986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G039082P01AtanPositive.hi) = N3.frac (1423696568138) 1099511627776 := root129_rup_cert (1423696568138 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082P01AtanValue.lo = N3.frac (177962071017) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G039082P01AtanValue.hi = N3.frac (711848284069) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1423696568136 : Int) * 137438953472 = (177962071017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082P01AtanPositive.lo) = q11EdgeS003G039082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1423696568138 : Int) * 549755813888 = (711848284069 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082P01AtanPositive.hi) = q11EdgeS003G039082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082P01 : EV := ⟨⟨((80186464007 : Rat) / 1099511627776), ((80186464011 : Rat) / 1099511627776)⟩, ⟨((1477825897895 : Rat) / 2199023255552), ((1477825897897 : Rat) / 2199023255552)⟩, ⟨((177962071017 : Rat) / 137438953472), ((711848284069 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G039082P01AtU_exact : edge q11EdgeS003G039082P01U q11EdgeS003G039082Y = q11EdgeS003G039082P01 := by
  refine q11Edge082_exact q11EdgeS003G039082P01U q11EdgeS003G039082Y q11EdgeS003G039082P01LogArgument q11EdgeS003G039082P01AtanArgument q11EdgeS003G039082P01LogValue q11EdgeS003G039082P01AtanValue q11EdgeS003G039082P01
    q11EdgeS003G039082P01LogArgument_exact q11EdgeS003G039082P01AtanArgument_exact q11EdgeS003G039082P01LogValue_exact q11EdgeS003G039082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P01U = N3.frac (4998246581654637050183) (2652805442394065022500) := rfl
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
  have hInt17 : 0 < (2652805442394065022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2652805442394065022499 rfl
  have hInt18 : (0 : Int) * 2652805442394065022500 ≤ (4998246581654637050183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4998246581654637050183 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082P01LogValue.lo = N3.frac (1477825897895) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G039082P01LogValue.hi = N3.frac (1477825897897) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1477825897895 : Int) * (2199023255552 : Int) = (1477825897895 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P01LogValue.lo) = N3.frac (1477825897895) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1477825897897 : Int) * (2199023255552 : Int) = (1477825897897 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P01LogValue.hi) = N3.frac (1477825897897) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082P01AtanValue.lo = N3.frac (177962071017) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G039082P01AtanValue.hi = N3.frac (711848284069) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1477825897895 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-721197357657 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P01LogValue.lo) - (1 : Rat)) = N3.frac (-721197357657) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4998246581654637050183 : Int) * (-721197357657 : Int) * (5833580860279460462661122129920000 : Int) = (-3604722227607456931533352508301231 : Int) * 2652805442394065022500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3604722227607456931533352508301231) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1139371261773332121613500416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (177962071017 : Int) * (1139371261773332121613500416 : Int) = (787140703878189899087578125 : Int) * 1061122176957626009 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082P01AtanValue.lo) = N3.frac (787140703878189899087578125) (1139371261773332121613500416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1139371261773332121613500416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3604722227607456931533352508301231 : Int) * 1139371261773332121613500416 + (787140703878189899087578125 : Int) * 5833580860279460462661122129920000) * (5833580860279460462661122129920000 : Int) = (425438176248875351795047491698769 : Int) * 5833580860279460462661122129920000 * 1139371261773332121613500416 := rfl
  have hBridge57 : ((q11EdgeS003G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P01AtanValue.lo)) = N3.frac (425438176248875351795047491698769) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1477825897897 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-721197357655 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P01LogValue.hi) - (1 : Rat)) = N3.frac (-721197357655) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1166716172055892092532224425984000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4998246581654637050183 : Int) * (-721197357655 : Int) * (1166716172055892092532224425984000 : Int) = (-720944445519492087674008646840173 : Int) * 2652805442394065022500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P01LogValue.hi) - (1 : Rat))) = N3.frac (-720944445519492087674008646840173) (1166716172055892092532224425984000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (711848284069 : Int) * (4557485047093328486454001664 : Int) = (3148562815517182677624765625 : Int) * 1061122176957626009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082P01AtanValue.hi) = N3.frac (3148562815517182677624765625) (4557485047093328486454001664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1166716172055892092532224425984000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1166716172055892092532224425984000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-720944445519492087674008646840173 : Int) * 4557485047093328486454001664 + (3148562815517182677624765625 : Int) * 1166716172055892092532224425984000) * (1166716172055892092532224425984000 : Int) = (85087635252906677797931353159827 : Int) * 1166716172055892092532224425984000 * 4557485047093328486454001664 := rfl
  have hBridge77 : ((q11EdgeS003G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P01AtanValue.hi)) = N3.frac (85087635252906677797931353159827) (1166716172055892092532224425984000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5833580860279460462661122129920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (80186464007 : Int) * 5833580860279460462661122129920000 ≤ (425438176248875351795047491698769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730667390941674023878092855967744 rfl
  have hInt80 : (425438176248875351795047491698769 : Int) * 1099511627776 < ((80186464007 : Int)+1) * 5833580860279460462661122129920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5102913469337786438783029273952255 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P01AtanValue.lo))) = N3.frac (80186464007) 1099511627776 := root129_rdn_cert (80186464007 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1166716172055892092532224425984000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((80186464011 : Int)-1) * 1166716172055892092532224425984000 < (85087635252906677797931353159827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89223754745057618858781024714751 rfl
  have hInt84 : (85087635252906677797931353159827 : Int) * 1099511627776 ≤ (80186464011 : Int) * 1166716172055892092532224425984000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1077492417310834473673443401269248 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P01AtanValue.hi))) = N3.frac (80186464011) 1099511627776 := root129_rup_cert (80186464011 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082P01.g.lo = N3.frac (80186464007) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (80186464007 : Int) * 1099511627776 = (80186464007 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P01AtanValue.lo))) = q11EdgeS003G039082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082P01.g.hi = N3.frac (80186464011) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (80186464011 : Int) * 1099511627776 = (80186464011 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P01AtanValue.hi))) = q11EdgeS003G039082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082P01.l.lo = N3.frac (1477825897895) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1477825897895 : Int) * 2199023255552 = (1477825897895 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P01LogValue.lo) = q11EdgeS003G039082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082P01.l.hi = N3.frac (1477825897897) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1477825897897 : Int) * 2199023255552 = (1477825897897 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P01LogValue.hi) = q11EdgeS003G039082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082P01.a.lo = N3.frac (177962071017) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (177962071017 : Int) * 137438953472 = (177962071017 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G039082P01AtanValue.lo = q11EdgeS003G039082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082P01.a.hi = N3.frac (711848284069) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (711848284069 : Int) * 549755813888 = (711848284069 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G039082P01AtanValue.hi = q11EdgeS003G039082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082P01_exact : edge (q11EdgeS003G039082X - pinnedEdge 1) q11EdgeS003G039082Y = q11EdgeS003G039082P01 := by
  rw [q11EdgeS003G039082P01U_exact]
  exact q11EdgeS003G039082P01AtU_exact

end Li2Lean.P0.Q11Data
end
