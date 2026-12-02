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
def q11EdgeS003G039082P02U : Rat := ((9333291802710757844741 : Rat) / 5305610884788130045000)
def q11EdgeS003G039082P02LogArgument : Rat := ((95123606079134991780484404940424871461357081 : Rat) / 28149506860782284146139968527831702025000000)
def q11EdgeS003G039082P02AtanArgument : Rat := ((9333291802710757844741 : Rat) / 2830772015650000000000)
theorem q11EdgeS003G039082P02U_exact : q11EdgeS003G039082X - pinnedEdge 2 = q11EdgeS003G039082P02U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 32 - (16 : Int) * 5305610884788130045000) * (5305610884788130045000 : Int) = (9333291802710757844741 : Int) * 5305610884788130045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G039082X - pinnedEdge 2) = N3.frac (9333291802710757844741) (5305610884788130045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082P02U = N3.frac (9333291802710757844741) (5305610884788130045000) := rfl
  have hInt9 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9333291802710757844741 : Int) * 5305610884788130045000 = (9333291802710757844741 : Int) * 5305610884788130045000 := rfl
  have hBridge12 : (q11EdgeS003G039082X - pinnedEdge 2) = q11EdgeS003G039082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082P02LogArgument_exact : q11EdgeS003G039082P02U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082P02LogArgument := by
  have hBridge1 : q11EdgeS003G039082P02U = N3.frac (9333291802710757844741) (5305610884788130045000) := rfl
  have hInt2 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9333291802710757844741 : Int) * (9333291802710757844741 : Int) * (28149506860782284146139968527831702025000000 : Int) = (87110335874547827935561904940424871461357081 : Int) * 5305610884788130045000 * 5305610884788130045000 := rfl
  have hBridge6 : (q11EdgeS003G039082P02U * q11EdgeS003G039082P02U) = N3.frac (87110335874547827935561904940424871461357081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02U ^ 2) = (q11EdgeS003G039082P02U * q11EdgeS003G039082P02U) := pow_two q11EdgeS003G039082P02U
  have hBridge8 : (q11EdgeS003G039082P02U ^ 2) = N3.frac (87110335874547827935561904940424871461357081) (28149506860782284146139968527831702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((87110335874547827935561904940424871461357081 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 28149506860782284146139968527831702025000000) * (28149506860782284146139968527831702025000000 : Int) = (95123606079134991780484404940424871461357081 : Int) * 28149506860782284146139968527831702025000000 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082P02U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (95123606079134991780484404940424871461357081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082P02LogArgument = N3.frac (95123606079134991780484404940424871461357081) (28149506860782284146139968527831702025000000) := rfl
  have hInt23 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95123606079134991780484404940424871461357081 : Int) * 28149506860782284146139968527831702025000000 = (95123606079134991780484404940424871461357081 : Int) * 28149506860782284146139968527831702025000000 := rfl
  have hBridge26 : ((q11EdgeS003G039082P02U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082P02AtanArgument_exact : q11EdgeS003G039082P02U / q11EdgeS003G039082Y = q11EdgeS003G039082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G039082P02U = N3.frac (9333291802710757844741) (5305610884788130045000) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9333291802710757844741 : Int) * 1061122176957626009 * (2830772015650000000000 : Int) = (9333291802710757844741 : Int) * 5305610884788130045000 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082P02U / q11EdgeS003G039082Y) = N3.frac (9333291802710757844741) (2830772015650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082P02AtanArgument = N3.frac (9333291802710757844741) (2830772015650000000000) := rfl
  have hInt10 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9333291802710757844741 : Int) * 2830772015650000000000 = (9333291802710757844741 : Int) * 2830772015650000000000 := rfl
  have hBridge13 : (q11EdgeS003G039082P02U / q11EdgeS003G039082Y) = q11EdgeS003G039082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082P02LogK : Int := 2
def q11EdgeS003G039082P02LogDown : Rat := ((928875161803 : Rat) / 1099511627776)
def q11EdgeS003G039082P02LogUp : Rat := ((232218790451 : Rat) / 274877906944)
def q11EdgeS003G039082P02LogY : Rat := ((-170636465973 : Rat) / 2028386789579)
theorem q11EdgeS003G039082P02LogK_exact : logRed q11EdgeS003G039082P02LogArgument = q11EdgeS003G039082P02LogK := by
  have hBridge1 : q11EdgeS003G039082P02LogArgument = N3.frac (95123606079134991780484404940424871461357081) (28149506860782284146139968527831702025000000) := rfl
  have hInt2 : (28149506860782284146139968527831702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2622699057057029326282839959852268914017321 : Int) * 95123606079134991780484404940424871461357081 + (-8862698490650521362824755256121594471430648 : Int) * 28149506860782284146139968527831702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082P02LogArgument.num = (95123606079134991780484404940424871461357081 : Int) ∧ q11EdgeS003G039082P02LogArgument.den = (28149506860782284146139968527831702025000000 : Nat) := N3.canonical hInt2 (2622699057057029326282839959852268914017321) (-8862698490650521362824755256121594471430648) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 95123606079134991780484404940424871461357081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (95123606079134991780484404940424871461357081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 95123606079134991780484404940424871461357081 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (95123606079134991780484404940424871461357081 : Int) * 1 * (112598027443129136584559874111326808100000000 : Int) = (95123606079134991780484404940424871461357081 : Int) * 28149506860782284146139968527831702025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082P02LogArgument / pow2z (2 : Int)) = N3.frac (95123606079134991780484404940424871461357081) (112598027443129136584559874111326808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (95123606079134991780484404940424871461357081 : Int) * 3 ≤ (4 : Int) * 112598027443129136584559874111326808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165021291535111570996786281624032618015928757 rfl
  have hBridge42 : (q11EdgeS003G039082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (112598027443129136584559874111326808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112598027443129136584559874111326808099999999 rfl
  have hInt45 : (2 : Int) * 112598027443129136584559874111326808100000000 ≤ (95123606079134991780484404940424871461357081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60174763351146702172333466598620998184071243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G039082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G039082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 95123606079134991780484404940424871461357081 : Int) - (Nat.log2 28149506860782284146139968527831702025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G039082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G039082P02LogDown_exact : rdn (q11EdgeS003G039082P02LogArgument / pow2z q11EdgeS003G039082P02LogK) = q11EdgeS003G039082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G039082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P02LogArgument = N3.frac (95123606079134991780484404940424871461357081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (112598027443129136584559874111326808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95123606079134991780484404940424871461357081 : Int) * 1 * (112598027443129136584559874111326808100000000 : Int) = (95123606079134991780484404940424871461357081 : Int) * 28149506860782284146139968527831702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P02LogArgument / pow2z q11EdgeS003G039082P02LogK) = N3.frac (95123606079134991780484404940424871461357081) (112598027443129136584559874111326808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (112598027443129136584559874111326808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (928875161803 : Int) * 112598027443129136584559874111326808100000000 ≤ (95123606079134991780484404940424871461357081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57512756994048689129287016613261007993881856 rfl
  have hInt18 : (95123606079134991780484404940424871461357081 : Int) * 1099511627776 < ((928875161803 : Int)+1) * 112598027443129136584559874111326808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55085270449080447455272857498065800106118143 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082P02LogArgument / pow2z q11EdgeS003G039082P02LogK)) = N3.frac (928875161803) 1099511627776 := root129_rdn_cert (928875161803 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P02LogDown = N3.frac (928875161803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (928875161803 : Int) * 1099511627776 = (928875161803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082P02LogArgument / pow2z q11EdgeS003G039082P02LogK)) = q11EdgeS003G039082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P02LogUp_exact : rup (q11EdgeS003G039082P02LogArgument / pow2z q11EdgeS003G039082P02LogK) = q11EdgeS003G039082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G039082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P02LogArgument = N3.frac (95123606079134991780484404940424871461357081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (112598027443129136584559874111326808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95123606079134991780484404940424871461357081 : Int) * 1 * (112598027443129136584559874111326808100000000 : Int) = (95123606079134991780484404940424871461357081 : Int) * 28149506860782284146139968527831702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P02LogArgument / pow2z q11EdgeS003G039082P02LogK) = N3.frac (95123606079134991780484404940424871461357081) (112598027443129136584559874111326808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (112598027443129136584559874111326808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((928875161804 : Int)-1) * 112598027443129136584559874111326808100000000 < (95123606079134991780484404940424871461357081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57512756994048689129287016613261007993881855 rfl
  have hInt18 : (95123606079134991780484404940424871461357081 : Int) * 1099511627776 ≤ (928875161804 : Int) * 112598027443129136584559874111326808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55085270449080447455272857498065800106118144 rfl
  have hBridge19 : (rup (q11EdgeS003G039082P02LogArgument / pow2z q11EdgeS003G039082P02LogK)) = N3.frac (928875161804) 1099511627776 := root129_rup_cert (928875161804 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P02LogUp = N3.frac (232218790451) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (928875161804 : Int) * 274877906944 = (232218790451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082P02LogArgument / pow2z q11EdgeS003G039082P02LogK)) = q11EdgeS003G039082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P02LogY_exact : logCoordinate q11EdgeS003G039082P02LogDown = q11EdgeS003G039082P02LogY := by
  have hBridge1 : q11EdgeS003G039082P02LogDown = N3.frac (928875161803) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((928875161803 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-170636465973 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082P02LogDown - (1 : Rat)) = N3.frac (-170636465973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((928875161803 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2028386789579 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082P02LogDown + (1 : Rat)) = N3.frac (2028386789579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-170636465973 : Int) * 1099511627776 * (2028386789579 : Int) = (-170636465973 : Int) * 1099511627776 * (2028386789579 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082P02LogDown - (1 : Rat)) / (q11EdgeS003G039082P02LogDown + (1 : Rat))) = N3.frac (-170636465973) (2028386789579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082P02LogDown = ((q11EdgeS003G039082P02LogDown - (1 : Rat)) / (q11EdgeS003G039082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082P02LogDown = N3.frac (-170636465973) (2028386789579) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hInt23 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-170636465973 : Int) * 2028386789579 = (-170636465973 : Int) * 2028386789579 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082P02LogDown = q11EdgeS003G039082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082P02LogH0 : Rat := ((454983977732449038817636806829736604033611447410623071198999638549003063511687223257121271782870042998479858612190898297229612 : Rat) / 453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385)
def q11EdgeS003G039082P02LogH1 : Rat := ((110794044815880805678967784619712003044368900131183009843930352813636552699880633315339346282378508289 : Rat) / 330969650710194248236758003412797105582171281765618976158524543621100936532873945739388840952068897955)
def q11EdgeS003G039082P02LogH2 : Rat := ((5390105317974227363585002717924241726264397043309235460703074970287541527392 : Rat) / 26814232458356636832925829114663619463312612365258609795253762413378098380585)
def q11EdgeS003G039082P02LogH3 : Rat := ((187237766566002247934625809245564917747940254089095 : Rat) / 1303448326675181425575805473118712723303901808130237)
def q11EdgeS003G039082P02LogH4 : Rat := ((45519933881202419734500212 : Rat) / 407320943845721639876726859)
def q11EdgeS003G039082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P02LogP1 : Rat := ((29116803519754786836729 : Rat) / 4114352968138602422997241)
def q11EdgeS003G039082P02LogP2 : Rat := ((847788247208004743409101354467601370103419441 : Rat) / 16927900346430927604880590559983282120829893612081)
def q11EdgeS003G039082P02LogP3 : Rat := ((24684883820312773847188967740755304867403614763698319230458671448489 : Rat) / 69647357034692563202404750947178232372240551598074311156503278995787268521)
def q11EdgeS003G039082P02LogP4 : Rat := ((718744912104020962608239655579512861070886921039065165994596394008641272603163920776752481 : Rat) / 286553810138696318819703899058698792711836607589280498838549388416537607387769649990812849309150561)
def q11EdgeS003G039082P02LogP5 : Rat := ((20927554386556202456743416948141486856440555378707794948267317814531871433881294013045838919252926804735392674649 : Rat) / 1178983519275570743390837667860748581420421224005539890003788737811499131382893474231948366083446092398672539175165356602201)
def q11EdgeS003G039082P02LogP6 : Rat := ((609343489222339364559686032012030547144583050564976998557163065483470438516414258094858493935402850855507899971888025784598997380383121 : Rat) / 4850754341917939670409467836981269173753053377650441252871136376680362589418894753878490730594127670383131303869751524971356481997707824514157527441)
theorem q11EdgeS003G039082P02LogH6_exact : hsum (q11EdgeS003G039082P02LogY ^ 2) 6 0 = q11EdgeS003G039082P02LogH6 := by
  have hBridge1 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hInt2 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170636465973 : Int) * (-170636465973 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 2028386789579 * 2028386789579 := rfl
  have hBridge6 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02LogY ^ 2) = (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) := pow_two q11EdgeS003G039082P02LogY
  have hBridge8 : (q11EdgeS003G039082P02LogY ^ 2) = N3.frac (29116803519754786836729) (4114352968138602422997241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082P02LogH5_exact : hsum (q11EdgeS003G039082P02LogY ^ 2) 5 1 = q11EdgeS003G039082P02LogH5 := by
  have hBridge1 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hInt2 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170636465973 : Int) * (-170636465973 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 2028386789579 * 2028386789579 := rfl
  have hBridge6 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02LogY ^ 2) = (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) := pow_two q11EdgeS003G039082P02LogY
  have hBridge8 : (q11EdgeS003G039082P02LogY ^ 2) = N3.frac (29116803519754786836729) (4114352968138602422997241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29116803519754786836729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4114352968138602422997241 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH6)) = q11EdgeS003G039082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P02LogY ^ 2) 5 0 q11EdgeS003G039082P02LogH6 q11EdgeS003G039082P02LogH5 q11EdgeS003G039082P02LogH6_exact hBridge32
theorem q11EdgeS003G039082P02LogH4_exact : hsum (q11EdgeS003G039082P02LogY ^ 2) 4 2 = q11EdgeS003G039082P02LogH4 := by
  have hBridge1 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hInt2 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170636465973 : Int) * (-170636465973 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 2028386789579 * 2028386789579 := rfl
  have hBridge6 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02LogY ^ 2) = (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) := pow_two q11EdgeS003G039082P02LogY
  have hBridge8 : (q11EdgeS003G039082P02LogY ^ 2) = N3.frac (29116803519754786836729) (4114352968138602422997241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P02LogH4 = N3.frac (45519933881202419734500212) (407320943845721639876726859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45257882649524626652969651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29116803519754786836729 : Int) * (1 : Int) * (45257882649524626652969651 : Int) = (29116803519754786836729 : Int) * 4114352968138602422997241 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH5) = N3.frac (29116803519754786836729) (45257882649524626652969651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45257882649524626652969651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (407320943845721639876726859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45257882649524626652969651 + (29116803519754786836729 : Int) * 9) * (407320943845721639876726859 : Int) = (45519933881202419734500212 : Int) * 9 * 45257882649524626652969651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH5)) = N3.frac (45519933881202419734500212) (407320943845721639876726859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (407320943845721639876726859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (407320943845721639876726859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45519933881202419734500212 : Int) * 407320943845721639876726859 = (45519933881202419734500212 : Int) * 407320943845721639876726859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH5)) = q11EdgeS003G039082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P02LogY ^ 2) 4 1 q11EdgeS003G039082P02LogH5 q11EdgeS003G039082P02LogH4 q11EdgeS003G039082P02LogH5_exact hBridge32
theorem q11EdgeS003G039082P02LogH3_exact : hsum (q11EdgeS003G039082P02LogY ^ 2) 3 3 = q11EdgeS003G039082P02LogH3 := by
  have hBridge1 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hInt2 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170636465973 : Int) * (-170636465973 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 2028386789579 * 2028386789579 := rfl
  have hBridge6 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02LogY ^ 2) = (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) := pow_two q11EdgeS003G039082P02LogY
  have hBridge8 : (q11EdgeS003G039082P02LogY ^ 2) = N3.frac (29116803519754786836729) (4114352968138602422997241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P02LogH3 = N3.frac (187237766566002247934625809245564917747940254089095) (1303448326675181425575805473118712723303901808130237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P02LogH4 = N3.frac (45519933881202419734500212) (407320943845721639876726859) := rfl
  have hInt19 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (407320943845721639876726859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186206903810740203653686496159816103329128829732891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29116803519754786836729 : Int) * (45519933881202419734500212 : Int) * (186206903810740203653686496159816103329128829732891 : Int) = (147266107894577754419901869392687774115917765172 : Int) * 4114352968138602422997241 * 407320943845721639876726859 := rfl
  have hBridge23 : ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH4) = N3.frac (147266107894577754419901869392687774115917765172) (186206903810740203653686496159816103329128829732891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186206903810740203653686496159816103329128829732891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1303448326675181425575805473118712723303901808130237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 186206903810740203653686496159816103329128829732891 + (147266107894577754419901869392687774115917765172 : Int) * 7) * (1303448326675181425575805473118712723303901808130237 : Int) = (187237766566002247934625809245564917747940254089095 : Int) * 7 * 186206903810740203653686496159816103329128829732891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH4)) = N3.frac (187237766566002247934625809245564917747940254089095) (1303448326675181425575805473118712723303901808130237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1303448326675181425575805473118712723303901808130237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1303448326675181425575805473118712723303901808130237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (187237766566002247934625809245564917747940254089095 : Int) * 1303448326675181425575805473118712723303901808130237 = (187237766566002247934625809245564917747940254089095 : Int) * 1303448326675181425575805473118712723303901808130237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH4)) = q11EdgeS003G039082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P02LogY ^ 2) 3 2 q11EdgeS003G039082P02LogH4 q11EdgeS003G039082P02LogH3 q11EdgeS003G039082P02LogH4_exact hBridge32
theorem q11EdgeS003G039082P02LogH2_exact : hsum (q11EdgeS003G039082P02LogY ^ 2) 2 4 = q11EdgeS003G039082P02LogH2 := by
  have hBridge1 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hInt2 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170636465973 : Int) * (-170636465973 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 2028386789579 * 2028386789579 := rfl
  have hBridge6 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02LogY ^ 2) = (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) := pow_two q11EdgeS003G039082P02LogY
  have hBridge8 : (q11EdgeS003G039082P02LogY ^ 2) = N3.frac (29116803519754786836729) (4114352968138602422997241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P02LogH2 = N3.frac (5390105317974227363585002717924241726264397043309235460703074970287541527392) (26814232458356636832925829114663619463312612365258609795253762413378098380585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P02LogH3 = N3.frac (187237766566002247934625809245564917747940254089095) (1303448326675181425575805473118712723303901808130237) := rfl
  have hInt19 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1303448326675181425575805473118712723303901808130237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5362846491671327366585165822932723892662522473051721959050752482675619676117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29116803519754786836729 : Int) * (187237766566002247934625809245564917747940254089095 : Int) * (5362846491671327366585165822932723892662522473051721959050752482675619676117 : Int) = (5451765260579999399967378998303566720374914051502700330464497522384370255 : Int) * 4114352968138602422997241 * 1303448326675181425575805473118712723303901808130237 := rfl
  have hBridge23 : ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH3) = N3.frac (5451765260579999399967378998303566720374914051502700330464497522384370255) (5362846491671327366585165822932723892662522473051721959050752482675619676117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5362846491671327366585165822932723892662522473051721959050752482675619676117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26814232458356636832925829114663619463312612365258609795253762413378098380585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5362846491671327366585165822932723892662522473051721959050752482675619676117 + (5451765260579999399967378998303566720374914051502700330464497522384370255 : Int) * 5) * (26814232458356636832925829114663619463312612365258609795253762413378098380585 : Int) = (5390105317974227363585002717924241726264397043309235460703074970287541527392 : Int) * 5 * 5362846491671327366585165822932723892662522473051721959050752482675619676117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH3)) = N3.frac (5390105317974227363585002717924241726264397043309235460703074970287541527392) (26814232458356636832925829114663619463312612365258609795253762413378098380585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26814232458356636832925829114663619463312612365258609795253762413378098380585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26814232458356636832925829114663619463312612365258609795253762413378098380585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5390105317974227363585002717924241726264397043309235460703074970287541527392 : Int) * 26814232458356636832925829114663619463312612365258609795253762413378098380585 = (5390105317974227363585002717924241726264397043309235460703074970287541527392 : Int) * 26814232458356636832925829114663619463312612365258609795253762413378098380585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH3)) = q11EdgeS003G039082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P02LogY ^ 2) 2 3 q11EdgeS003G039082P02LogH3 q11EdgeS003G039082P02LogH2 q11EdgeS003G039082P02LogH3_exact hBridge32
theorem q11EdgeS003G039082P02LogH1_exact : hsum (q11EdgeS003G039082P02LogY ^ 2) 1 5 = q11EdgeS003G039082P02LogH1 := by
  have hBridge1 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hInt2 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170636465973 : Int) * (-170636465973 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 2028386789579 * 2028386789579 := rfl
  have hBridge6 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02LogY ^ 2) = (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) := pow_two q11EdgeS003G039082P02LogY
  have hBridge8 : (q11EdgeS003G039082P02LogY ^ 2) = N3.frac (29116803519754786836729) (4114352968138602422997241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P02LogH1 = N3.frac (110794044815880805678967784619712003044368900131183009843930352813636552699880633315339346282378508289) (330969650710194248236758003412797105582171281765618976158524543621100936532873945739388840952068897955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P02LogH2 = N3.frac (5390105317974227363585002717924241726264397043309235460703074970287541527392) (26814232458356636832925829114663619463312612365258609795253762413378098380585) := rfl
  have hInt19 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26814232458356636832925829114663619463312612365258609795253762413378098380585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110323216903398082745586001137599035194057093921872992052841514540366978844291315246462946984022965985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29116803519754786836729 : Int) * (5390105317974227363585002717924241726264397043309235460703074970287541527392 : Int) * (110323216903398082745586001137599035194057093921872992052841514540366978844291315246462946984022965985 : Int) = (156942637494240977793927827370989283437268736436672597029612757756524618529772689625466432785180768 : Int) * 4114352968138602422997241 * 26814232458356636832925829114663619463312612365258609795253762413378098380585 := rfl
  have hBridge23 : ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH2) = N3.frac (156942637494240977793927827370989283437268736436672597029612757756524618529772689625466432785180768) (110323216903398082745586001137599035194057093921872992052841514540366978844291315246462946984022965985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110323216903398082745586001137599035194057093921872992052841514540366978844291315246462946984022965985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (330969650710194248236758003412797105582171281765618976158524543621100936532873945739388840952068897955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 110323216903398082745586001137599035194057093921872992052841514540366978844291315246462946984022965985 + (156942637494240977793927827370989283437268736436672597029612757756524618529772689625466432785180768 : Int) * 3) * (330969650710194248236758003412797105582171281765618976158524543621100936532873945739388840952068897955 : Int) = (110794044815880805678967784619712003044368900131183009843930352813636552699880633315339346282378508289 : Int) * 3 * 110323216903398082745586001137599035194057093921872992052841514540366978844291315246462946984022965985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH2)) = N3.frac (110794044815880805678967784619712003044368900131183009843930352813636552699880633315339346282378508289) (330969650710194248236758003412797105582171281765618976158524543621100936532873945739388840952068897955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (330969650710194248236758003412797105582171281765618976158524543621100936532873945739388840952068897955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (330969650710194248236758003412797105582171281765618976158524543621100936532873945739388840952068897955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110794044815880805678967784619712003044368900131183009843930352813636552699880633315339346282378508289 : Int) * 330969650710194248236758003412797105582171281765618976158524543621100936532873945739388840952068897955 = (110794044815880805678967784619712003044368900131183009843930352813636552699880633315339346282378508289 : Int) * 330969650710194248236758003412797105582171281765618976158524543621100936532873945739388840952068897955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH2)) = q11EdgeS003G039082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P02LogY ^ 2) 1 4 q11EdgeS003G039082P02LogH2 q11EdgeS003G039082P02LogH1 q11EdgeS003G039082P02LogH2_exact hBridge32
theorem q11EdgeS003G039082P02LogH0_exact : hsum (q11EdgeS003G039082P02LogY ^ 2) 0 6 = q11EdgeS003G039082P02LogH0 := by
  have hBridge1 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hInt2 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170636465973 : Int) * (-170636465973 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 2028386789579 * 2028386789579 := rfl
  have hBridge6 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02LogY ^ 2) = (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) := pow_two q11EdgeS003G039082P02LogY
  have hBridge8 : (q11EdgeS003G039082P02LogY ^ 2) = N3.frac (29116803519754786836729) (4114352968138602422997241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P02LogH0 = N3.frac (454983977732449038817636806829736604033611447410623071198999638549003063511687223257121271782870042998479858612190898297229612) (453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P02LogH1 = N3.frac (110794044815880805678967784619712003044368900131183009843930352813636552699880633315339346282378508289) (330969650710194248236758003412797105582171281765618976158524543621100936532873945739388840952068897955) := rfl
  have hInt19 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (330969650710194248236758003412797105582171281765618976158524543621100936532873945739388840952068897955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29116803519754786836729 : Int) * (110794044815880805678967784619712003044368900131183009843930352813636552699880633315339346282378508289 : Int) * (453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385 : Int) = (1075322811354302612164304703348400186749276168490213547540974491575897929273235677821150840743297424990931029752236005382227 : Int) * 4114352968138602422997241 * 330969650710194248236758003412797105582171281765618976158524543621100936532873945739388840952068897955 := rfl
  have hBridge23 : ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH1) = N3.frac (1075322811354302612164304703348400186749276168490213547540974491575897929273235677821150840743297424990931029752236005382227) (453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385 + (1075322811354302612164304703348400186749276168490213547540974491575897929273235677821150840743297424990931029752236005382227 : Int) * 1) * (453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385 : Int) = (454983977732449038817636806829736604033611447410623071198999638549003063511687223257121271782870042998479858612190898297229612 : Int) * 1 * 453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH1)) = N3.frac (454983977732449038817636806829736604033611447410623071198999638549003063511687223257121271782870042998479858612190898297229612) (453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (454983977732449038817636806829736604033611447410623071198999638549003063511687223257121271782870042998479858612190898297229612 : Int) * 453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385 = (454983977732449038817636806829736604033611447410623071198999638549003063511687223257121271782870042998479858612190898297229612 : Int) * 453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P02LogY ^ 2) * q11EdgeS003G039082P02LogH1)) = q11EdgeS003G039082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P02LogY ^ 2) 0 5 q11EdgeS003G039082P02LogH1 q11EdgeS003G039082P02LogH0 q11EdgeS003G039082P02LogH1_exact hBridge32
theorem q11EdgeS003G039082P02LogP0_exact : (q11EdgeS003G039082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P02LogP0 := by
  have hBridge1 : q11EdgeS003G039082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082P02LogP1_exact : (q11EdgeS003G039082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P02LogP1 := by
  have hBridge1 : q11EdgeS003G039082P02LogP1 = N3.frac (29116803519754786836729) (4114352968138602422997241) := rfl
  have hBridge2 : q11EdgeS003G039082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hInt4 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170636465973 : Int) * (-170636465973 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 2028386789579 * 2028386789579 := rfl
  have hBridge8 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P02LogY ^ 2) = (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) := pow_two q11EdgeS003G039082P02LogY
  have hBridge10 : (q11EdgeS003G039082P02LogY ^ 2) = N3.frac (29116803519754786836729) (4114352968138602422997241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29116803519754786836729 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 1 * 4114352968138602422997241 := rfl
  have hBridge15 : (q11EdgeS003G039082P02LogP0 * (q11EdgeS003G039082P02LogY ^ 2)) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29116803519754786836729 : Int) * 4114352968138602422997241 = (29116803519754786836729 : Int) * 4114352968138602422997241 := rfl
  have hBridge19 : (q11EdgeS003G039082P02LogP0 * (q11EdgeS003G039082P02LogY ^ 2)) = q11EdgeS003G039082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P02LogY ^ 2) 0 q11EdgeS003G039082P02LogP0 q11EdgeS003G039082P02LogP1 q11EdgeS003G039082P02LogP0_exact hBridge19
theorem q11EdgeS003G039082P02LogP2_exact : (q11EdgeS003G039082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P02LogP2 := by
  have hBridge1 : q11EdgeS003G039082P02LogP2 = N3.frac (847788247208004743409101354467601370103419441) (16927900346430927604880590559983282120829893612081) := rfl
  have hBridge2 : q11EdgeS003G039082P02LogP1 = N3.frac (29116803519754786836729) (4114352968138602422997241) := rfl
  have hBridge3 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hInt4 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170636465973 : Int) * (-170636465973 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 2028386789579 * 2028386789579 := rfl
  have hBridge8 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P02LogY ^ 2) = (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) := pow_two q11EdgeS003G039082P02LogY
  have hBridge10 : (q11EdgeS003G039082P02LogY ^ 2) = N3.frac (29116803519754786836729) (4114352968138602422997241) := hBridge9.trans hBridge8
  have hInt11 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16927900346430927604880590559983282120829893612081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29116803519754786836729 : Int) * (29116803519754786836729 : Int) * (16927900346430927604880590559983282120829893612081 : Int) = (847788247208004743409101354467601370103419441 : Int) * 4114352968138602422997241 * 4114352968138602422997241 := rfl
  have hBridge15 : (q11EdgeS003G039082P02LogP1 * (q11EdgeS003G039082P02LogY ^ 2)) = N3.frac (847788247208004743409101354467601370103419441) (16927900346430927604880590559983282120829893612081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16927900346430927604880590559983282120829893612081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16927900346430927604880590559983282120829893612081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (847788247208004743409101354467601370103419441 : Int) * 16927900346430927604880590559983282120829893612081 = (847788247208004743409101354467601370103419441 : Int) * 16927900346430927604880590559983282120829893612081 := rfl
  have hBridge19 : (q11EdgeS003G039082P02LogP1 * (q11EdgeS003G039082P02LogY ^ 2)) = q11EdgeS003G039082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P02LogY ^ 2) 1 q11EdgeS003G039082P02LogP1 q11EdgeS003G039082P02LogP2 q11EdgeS003G039082P02LogP1_exact hBridge19
theorem q11EdgeS003G039082P02LogP3_exact : (q11EdgeS003G039082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P02LogP3 := by
  have hBridge1 : q11EdgeS003G039082P02LogP3 = N3.frac (24684883820312773847188967740755304867403614763698319230458671448489) (69647357034692563202404750947178232372240551598074311156503278995787268521) := rfl
  have hBridge2 : q11EdgeS003G039082P02LogP2 = N3.frac (847788247208004743409101354467601370103419441) (16927900346430927604880590559983282120829893612081) := rfl
  have hBridge3 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hInt4 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170636465973 : Int) * (-170636465973 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 2028386789579 * 2028386789579 := rfl
  have hBridge8 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P02LogY ^ 2) = (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) := pow_two q11EdgeS003G039082P02LogY
  have hBridge10 : (q11EdgeS003G039082P02LogY ^ 2) = N3.frac (29116803519754786836729) (4114352968138602422997241) := hBridge9.trans hBridge8
  have hInt11 : (16927900346430927604880590559983282120829893612081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69647357034692563202404750947178232372240551598074311156503278995787268521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (847788247208004743409101354467601370103419441 : Int) * (29116803519754786836729 : Int) * (69647357034692563202404750947178232372240551598074311156503278995787268521 : Int) = (24684883820312773847188967740755304867403614763698319230458671448489 : Int) * 16927900346430927604880590559983282120829893612081 * 4114352968138602422997241 := rfl
  have hBridge15 : (q11EdgeS003G039082P02LogP2 * (q11EdgeS003G039082P02LogY ^ 2)) = N3.frac (24684883820312773847188967740755304867403614763698319230458671448489) (69647357034692563202404750947178232372240551598074311156503278995787268521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69647357034692563202404750947178232372240551598074311156503278995787268521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69647357034692563202404750947178232372240551598074311156503278995787268521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24684883820312773847188967740755304867403614763698319230458671448489 : Int) * 69647357034692563202404750947178232372240551598074311156503278995787268521 = (24684883820312773847188967740755304867403614763698319230458671448489 : Int) * 69647357034692563202404750947178232372240551598074311156503278995787268521 := rfl
  have hBridge19 : (q11EdgeS003G039082P02LogP2 * (q11EdgeS003G039082P02LogY ^ 2)) = q11EdgeS003G039082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P02LogY ^ 2) 2 q11EdgeS003G039082P02LogP2 q11EdgeS003G039082P02LogP3 q11EdgeS003G039082P02LogP2_exact hBridge19
theorem q11EdgeS003G039082P02LogP4_exact : (q11EdgeS003G039082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P02LogP4 := by
  have hBridge1 : q11EdgeS003G039082P02LogP4 = N3.frac (718744912104020962608239655579512861070886921039065165994596394008641272603163920776752481) (286553810138696318819703899058698792711836607589280498838549388416537607387769649990812849309150561) := rfl
  have hBridge2 : q11EdgeS003G039082P02LogP3 = N3.frac (24684883820312773847188967740755304867403614763698319230458671448489) (69647357034692563202404750947178232372240551598074311156503278995787268521) := rfl
  have hBridge3 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hInt4 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170636465973 : Int) * (-170636465973 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 2028386789579 * 2028386789579 := rfl
  have hBridge8 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P02LogY ^ 2) = (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) := pow_two q11EdgeS003G039082P02LogY
  have hBridge10 : (q11EdgeS003G039082P02LogY ^ 2) = N3.frac (29116803519754786836729) (4114352968138602422997241) := hBridge9.trans hBridge8
  have hInt11 : (69647357034692563202404750947178232372240551598074311156503278995787268521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (286553810138696318819703899058698792711836607589280498838549388416537607387769649990812849309150561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24684883820312773847188967740755304867403614763698319230458671448489 : Int) * (29116803519754786836729 : Int) * (286553810138696318819703899058698792711836607589280498838549388416537607387769649990812849309150561 : Int) = (718744912104020962608239655579512861070886921039065165994596394008641272603163920776752481 : Int) * 69647357034692563202404750947178232372240551598074311156503278995787268521 * 4114352968138602422997241 := rfl
  have hBridge15 : (q11EdgeS003G039082P02LogP3 * (q11EdgeS003G039082P02LogY ^ 2)) = N3.frac (718744912104020962608239655579512861070886921039065165994596394008641272603163920776752481) (286553810138696318819703899058698792711836607589280498838549388416537607387769649990812849309150561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (286553810138696318819703899058698792711836607589280498838549388416537607387769649990812849309150561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (286553810138696318819703899058698792711836607589280498838549388416537607387769649990812849309150561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (718744912104020962608239655579512861070886921039065165994596394008641272603163920776752481 : Int) * 286553810138696318819703899058698792711836607589280498838549388416537607387769649990812849309150561 = (718744912104020962608239655579512861070886921039065165994596394008641272603163920776752481 : Int) * 286553810138696318819703899058698792711836607589280498838549388416537607387769649990812849309150561 := rfl
  have hBridge19 : (q11EdgeS003G039082P02LogP3 * (q11EdgeS003G039082P02LogY ^ 2)) = q11EdgeS003G039082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P02LogY ^ 2) 3 q11EdgeS003G039082P02LogP3 q11EdgeS003G039082P02LogP4 q11EdgeS003G039082P02LogP3_exact hBridge19
theorem q11EdgeS003G039082P02LogP5_exact : (q11EdgeS003G039082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P02LogP5 := by
  have hBridge1 : q11EdgeS003G039082P02LogP5 = N3.frac (20927554386556202456743416948141486856440555378707794948267317814531871433881294013045838919252926804735392674649) (1178983519275570743390837667860748581420421224005539890003788737811499131382893474231948366083446092398672539175165356602201) := rfl
  have hBridge2 : q11EdgeS003G039082P02LogP4 = N3.frac (718744912104020962608239655579512861070886921039065165994596394008641272603163920776752481) (286553810138696318819703899058698792711836607589280498838549388416537607387769649990812849309150561) := rfl
  have hBridge3 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hInt4 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170636465973 : Int) * (-170636465973 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 2028386789579 * 2028386789579 := rfl
  have hBridge8 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P02LogY ^ 2) = (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) := pow_two q11EdgeS003G039082P02LogY
  have hBridge10 : (q11EdgeS003G039082P02LogY ^ 2) = N3.frac (29116803519754786836729) (4114352968138602422997241) := hBridge9.trans hBridge8
  have hInt11 : (286553810138696318819703899058698792711836607589280498838549388416537607387769649990812849309150561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1178983519275570743390837667860748581420421224005539890003788737811499131382893474231948366083446092398672539175165356602201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (718744912104020962608239655579512861070886921039065165994596394008641272603163920776752481 : Int) * (29116803519754786836729 : Int) * (1178983519275570743390837667860748581420421224005539890003788737811499131382893474231948366083446092398672539175165356602201 : Int) = (20927554386556202456743416948141486856440555378707794948267317814531871433881294013045838919252926804735392674649 : Int) * 286553810138696318819703899058698792711836607589280498838549388416537607387769649990812849309150561 * 4114352968138602422997241 := rfl
  have hBridge15 : (q11EdgeS003G039082P02LogP4 * (q11EdgeS003G039082P02LogY ^ 2)) = N3.frac (20927554386556202456743416948141486856440555378707794948267317814531871433881294013045838919252926804735392674649) (1178983519275570743390837667860748581420421224005539890003788737811499131382893474231948366083446092398672539175165356602201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1178983519275570743390837667860748581420421224005539890003788737811499131382893474231948366083446092398672539175165356602201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1178983519275570743390837667860748581420421224005539890003788737811499131382893474231948366083446092398672539175165356602201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20927554386556202456743416948141486856440555378707794948267317814531871433881294013045838919252926804735392674649 : Int) * 1178983519275570743390837667860748581420421224005539890003788737811499131382893474231948366083446092398672539175165356602201 = (20927554386556202456743416948141486856440555378707794948267317814531871433881294013045838919252926804735392674649 : Int) * 1178983519275570743390837667860748581420421224005539890003788737811499131382893474231948366083446092398672539175165356602201 := rfl
  have hBridge19 : (q11EdgeS003G039082P02LogP4 * (q11EdgeS003G039082P02LogY ^ 2)) = q11EdgeS003G039082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P02LogY ^ 2) 4 q11EdgeS003G039082P02LogP4 q11EdgeS003G039082P02LogP5 q11EdgeS003G039082P02LogP4_exact hBridge19
theorem q11EdgeS003G039082P02LogP6_exact : (q11EdgeS003G039082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P02LogP6 := by
  have hBridge1 : q11EdgeS003G039082P02LogP6 = N3.frac (609343489222339364559686032012030547144583050564976998557163065483470438516414258094858493935402850855507899971888025784598997380383121) (4850754341917939670409467836981269173753053377650441252871136376680362589418894753878490730594127670383131303869751524971356481997707824514157527441) := rfl
  have hBridge2 : q11EdgeS003G039082P02LogP5 = N3.frac (20927554386556202456743416948141486856440555378707794948267317814531871433881294013045838919252926804735392674649) (1178983519275570743390837667860748581420421224005539890003788737811499131382893474231948366083446092398672539175165356602201) := rfl
  have hBridge3 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hInt4 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170636465973 : Int) * (-170636465973 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 2028386789579 * 2028386789579 := rfl
  have hBridge8 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P02LogY ^ 2) = (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) := pow_two q11EdgeS003G039082P02LogY
  have hBridge10 : (q11EdgeS003G039082P02LogY ^ 2) = N3.frac (29116803519754786836729) (4114352968138602422997241) := hBridge9.trans hBridge8
  have hInt11 : (1178983519275570743390837667860748581420421224005539890003788737811499131382893474231948366083446092398672539175165356602201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4850754341917939670409467836981269173753053377650441252871136376680362589418894753878490730594127670383131303869751524971356481997707824514157527441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20927554386556202456743416948141486856440555378707794948267317814531871433881294013045838919252926804735392674649 : Int) * (29116803519754786836729 : Int) * (4850754341917939670409467836981269173753053377650441252871136376680362589418894753878490730594127670383131303869751524971356481997707824514157527441 : Int) = (609343489222339364559686032012030547144583050564976998557163065483470438516414258094858493935402850855507899971888025784598997380383121 : Int) * 1178983519275570743390837667860748581420421224005539890003788737811499131382893474231948366083446092398672539175165356602201 * 4114352968138602422997241 := rfl
  have hBridge15 : (q11EdgeS003G039082P02LogP5 * (q11EdgeS003G039082P02LogY ^ 2)) = N3.frac (609343489222339364559686032012030547144583050564976998557163065483470438516414258094858493935402850855507899971888025784598997380383121) (4850754341917939670409467836981269173753053377650441252871136376680362589418894753878490730594127670383131303869751524971356481997707824514157527441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4850754341917939670409467836981269173753053377650441252871136376680362589418894753878490730594127670383131303869751524971356481997707824514157527441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4850754341917939670409467836981269173753053377650441252871136376680362589418894753878490730594127670383131303869751524971356481997707824514157527441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (609343489222339364559686032012030547144583050564976998557163065483470438516414258094858493935402850855507899971888025784598997380383121 : Int) * 4850754341917939670409467836981269173753053377650441252871136376680362589418894753878490730594127670383131303869751524971356481997707824514157527441 = (609343489222339364559686032012030547144583050564976998557163065483470438516414258094858493935402850855507899971888025784598997380383121 : Int) * 4850754341917939670409467836981269173753053377650441252871136376680362589418894753878490730594127670383131303869751524971356481997707824514157527441 := rfl
  have hBridge19 : (q11EdgeS003G039082P02LogP5 * (q11EdgeS003G039082P02LogY ^ 2)) = q11EdgeS003G039082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P02LogY ^ 2) 5 q11EdgeS003G039082P02LogP5 q11EdgeS003G039082P02LogP6 q11EdgeS003G039082P02LogP5_exact hBridge19
def q11EdgeS003G039082P02LogPositive : QI := ⟨((1338817393839 : Rat) / 1099511627776), ((1338817393841 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082P02LogPositive_exact : logPos q11EdgeS003G039082P02LogArgument q11EdgeS003G039082P02LogK = q11EdgeS003G039082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082P02LogArgument q11EdgeS003G039082P02LogK q11EdgeS003G039082P02LogDown q11EdgeS003G039082P02LogUp q11EdgeS003G039082P02LogY q11EdgeS003G039082P02LogH0 q11EdgeS003G039082P02LogP6 q11EdgeS003G039082P02LogPositive
    q11EdgeS003G039082P02LogDown_exact q11EdgeS003G039082P02LogUp_exact q11EdgeS003G039082P02LogY_exact q11EdgeS003G039082P02LogH0_exact q11EdgeS003G039082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P02LogDown = N3.frac (928875161803) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082P02LogUp = N3.frac (232218790451) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G039082P02LogY = N3.frac (-170636465973) (2028386789579) := rfl
  have hBridge7 : q11EdgeS003G039082P02LogH0 = N3.frac (454983977732449038817636806829736604033611447410623071198999638549003063511687223257121271782870042998479858612190898297229612) (453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385) := rfl
  have hBridge8 : q11EdgeS003G039082P02LogP6 = N3.frac (609343489222339364559686032012030547144583050564976998557163065483470438516414258094858493935402850855507899971888025784598997380383121) (4850754341917939670409467836981269173753053377650441252871136376680362589418894753878490730594127670383131303869751524971356481997707824514157527441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (928875161803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928875161802 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2028386789579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2028386789578 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-170636465973 : Int) * 1 < (0 : Int) * 2028386789579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170636465972 rfl
  have hBridge16 : q11EdgeS003G039082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G039082P02LogY) = N3.frac (170636465973) (2028386789579) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-170636465973) (2028386789579))
  have hInt18 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (920702319317521511535934265078908819699592977278731205792231245333868966486334352006880153993526894310320555033046380065847683605176400915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-170636465973 : Int) * (454983977732449038817636806829736604033611447410623071198999638549003063511687223257121271782870042998479858612190898297229612 : Int) * (920702319317521511535934265078908819699592977278731205792231245333868966486334352006880153993526894310320555033046380065847683605176400915 : Int) = (-77636858034603230110162239140874724038733914294386062647376858134906260339984774759132628122512189136391155284804963220275524328205992476 : Int) * 2028386789579 * 453908654921094736205472502126388203846862171242132857651458664057427165582413987579300120942126745573488927582438662291847385 := rfl
  have hBridge22 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogH0) = N3.frac (-77636858034603230110162239140874724038733914294386062647376858134906260339984774759132628122512189136391155284804963220275524328205992476) (920702319317521511535934265078908819699592977278731205792231245333868966486334352006880153993526894310320555033046380065847683605176400915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (920702319317521511535934265078908819699592977278731205792231245333868966486334352006880153993526894310320555033046380065847683605176400915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (920702319317521511535934265078908819699592977278731205792231245333868966486334352006880153993526894310320555033046380065847683605176400915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77636858034603230110162239140874724038733914294386062647376858134906260339984774759132628122512189136391155284804963220275524328205992476 : Int) * (920702319317521511535934265078908819699592977278731205792231245333868966486334352006880153993526894310320555033046380065847683605176400915 : Int) = (-155273716069206460220324478281749448077467828588772125294753716269812520679969549518265256245024378272782310569609926440551048656411984952 : Int) * 1 * 920702319317521511535934265078908819699592977278731205792231245333868966486334352006880153993526894310320555033046380065847683605176400915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogH0)) = N3.frac (-155273716069206460220324478281749448077467828588772125294753716269812520679969549518265256245024378272782310569609926440551048656411984952) (920702319317521511535934265078908819699592977278731205792231245333868966486334352006880153993526894310320555033046380065847683605176400915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4850754341917939670409467836981269173753053377650441252871136376680362589418894753878490730594127670383131303869751524971356481997707824514157527441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9839206026639324513528065850220293910105793871241000803004026831288163114205047245022077171691732820598490026373581594905089224452082282603120302519926585337339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170636465973 : Int) * (609343489222339364559686032012030547144583050564976998557163065483470438516414258094858493935402850855507899971888025784598997380383121 : Int) * (9839206026639324513528065850220293910105793871241000803004026831288163114205047245022077171691732820598490026373581594905089224452082282603120302519926585337339 : Int) = (103976219564556803212147307728984239184473218019003236039827025518782574275857510153375361206658395420053067713185758768359873443947660564220041733 : Int) * 2028386789579 * 4850754341917939670409467836981269173753053377650441252871136376680362589418894753878490730594127670383131303869751524971356481997707824514157527441 := rfl
  have hBridge32 : ((-q11EdgeS003G039082P02LogY) * q11EdgeS003G039082P02LogP6) = N3.frac (103976219564556803212147307728984239184473218019003236039827025518782574275857510153375361206658395420053067713185758768359873443947660564220041733) (9839206026639324513528065850220293910105793871241000803004026831288163114205047245022077171691732820598490026373581594905089224452082282603120302519926585337339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2028386789579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-170636465973 : Int) * (-170636465973 : Int) * (4114352968138602422997241 : Int) = (29116803519754786836729 : Int) * 2028386789579 * 2028386789579 := rfl
  have hBridge37 : (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) = N3.frac (29116803519754786836729) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G039082P02LogY ^ 2) = (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogY) := pow_two q11EdgeS003G039082P02LogY
  have hBridge39 : (q11EdgeS003G039082P02LogY ^ 2) = N3.frac (29116803519754786836729) (4114352968138602422997241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4114352968138602422997241 - (29116803519754786836729 : Int) * 1) * (4114352968138602422997241 : Int) = (4085236164618847636160512 : Int) * 1 * 4114352968138602422997241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G039082P02LogY ^ 2)) = N3.frac (4085236164618847636160512) (4114352968138602422997241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9839206026639324513528065850220293910105793871241000803004026831288163114205047245022077171691732820598490026373581594905089224452082282603120302519926585337339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4114352968138602422997241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9769575095388023718679716718697595547403815075705174510536402445302839669017144334828244149355712283341989077864223380982432429846930479245686770182000159490048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4085236164618847636160512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (103976219564556803212147307728984239184473218019003236039827025518782574275857510153375361206658395420053067713185758768359873443947660564220041733 : Int) * 4114352968138602422997241 * (9769575095388023718679716718697595547403815075705174510536402445302839669017144334828244149355712283341989077864223380982432429846930479245686770182000159490048 : Int) = (103976219564556803212147307728984239184473218019003236039827025518782574275857510153375361206658395420053067713185758768359873443947660564220041733 : Int) * 9839206026639324513528065850220293910105793871241000803004026831288163114205047245022077171691732820598490026373581594905089224452082282603120302519926585337339 * (4085236164618847636160512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G039082P02LogY) * q11EdgeS003G039082P02LogP6) / ((1 : Rat) - (q11EdgeS003G039082P02LogY ^ 2))) = N3.frac (103976219564556803212147307728984239184473218019003236039827025518782574275857510153375361206658395420053067713185758768359873443947660564220041733) (9769575095388023718679716718697595547403815075705174510536402445302839669017144334828244149355712283341989077864223380982432429846930479245686770182000159490048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9769575095388023718679716718697595547403815075705174510536402445302839669017144334828244149355712283341989077864223380982432429846930479245686770182000159490048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4884787547694011859339858359348797773701907537852587255268201222651419834508572167414122074677856141670994538932111690491216214923465239622843385091000079745024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (103976219564556803212147307728984239184473218019003236039827025518782574275857510153375361206658395420053067713185758768359873443947660564220041733 : Int) * (4884787547694011859339858359348797773701907537852587255268201222651419834508572167414122074677856141670994538932111690491216214923465239622843385091000079745024 : Int) = (103976219564556803212147307728984239184473218019003236039827025518782574275857510153375361206658395420053067713185758768359873443947660564220041733 : Int) * 1 * 9769575095388023718679716718697595547403815075705174510536402445302839669017144334828244149355712283341989077864223380982432429846930479245686770182000159490048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G039082P02LogY) * q11EdgeS003G039082P02LogP6) / ((1 : Rat) - (q11EdgeS003G039082P02LogY ^ 2)))) = N3.frac (103976219564556803212147307728984239184473218019003236039827025518782574275857510153375361206658395420053067713185758768359873443947660564220041733) (4884787547694011859339858359348797773701907537852587255268201222651419834508572167414122074677856141670994538932111690491216214923465239622843385091000079745024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G039082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G039082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G039082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G039082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((232218790451 : Int) * 1099511627776 - (928875161803 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G039082P02LogUp - q11EdgeS003G039082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (928875161803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (928875161803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (928875161803 : Int) = (1 : Int) * 1099511627776 * (928875161803 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G039082P02LogUp - q11EdgeS003G039082P02LogDown) / q11EdgeS003G039082P02LogDown) = N3.frac (1) (928875161803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (920702319317521511535934265078908819699592977278731205792231245333868966486334352006880153993526894310320555033046380065847683605176400915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4884787547694011859339858359348797773701907537852587255268201222651419834508572167414122074677856141670994538932111690491216214923465239622843385091000079745024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-155273716069206460220324478281749448077467828588772125294753716269812520679969549518265256245024378272782310569609926440551048656411984952 : Int) * 4884787547694011859339858359348797773701907537852587255268201222651419834508572167414122074677856141670994538932111690491216214923465239622843385091000079745024 - (103976219564556803212147307728984239184473218019003236039827025518782574275857510153375361206658395420053067713185758768359873443947660564220041733 : Int) * 920702319317521511535934265078908819699592977278731205792231245333868966486334352006880153993526894310320555033046380065847683605176400915) * (1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240 : Int) = (-317164900150380495955424300123242544890270937653291446492583517827189544841279330892449414615232599595079322534902900387199921873783814011326653439092611716374917 : Int) * 920702319317521511535934265078908819699592977278731205792231245333868966486334352006880153993526894310320555033046380065847683605176400915 * 4884787547694011859339858359348797773701907537852587255268201222651419834508572167414122074677856141670994538932111690491216214923465239622843385091000079745024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P02LogY) * q11EdgeS003G039082P02LogP6) / ((1 : Rat) - (q11EdgeS003G039082P02LogY ^ 2))))) = N3.frac (-317164900150380495955424300123242544890270937653291446492583517827189544841279330892449414615232599595079322534902900387199921873783814011326653439092611716374917) (1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G039082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (179352112375468689522347018084458078658603134352993592574907061645583785656528500028079700350854360060056009053121852954780411028436099744300337148669722624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-317164900150380495955424300123242544890270937653291446492583517827189544841279330892449414615232599595079322534902900387199921873783814011326653439092611716374917 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240) * (179352112375468689522347018084458078658603134352993592574907061645583785656528500028079700350854360060056009053121852954780411028436099744300337148669722624000000000000000000000 : Int) = (218387620107156129028157294364104134893016666080105585870906092115161572779788354165716435773199389806538743495743154083864024739287132079102397957849457000304294521339582097291 : Int) * 1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P02LogY) * q11EdgeS003G039082P02LogP6) / ((1 : Rat) - (q11EdgeS003G039082P02LogY ^ 2))))) + ((q11EdgeS003G039082P02LogK : Rat) * L2.lo)) = N3.frac (218387620107156129028157294364104134893016666080105585870906092115161572779788354165716435773199389806538743495743154083864024739287132079102397957849457000304294521339582097291) (179352112375468689522347018084458078658603134352993592574907061645583785656528500028079700350854360060056009053121852954780411028436099744300337148669722624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (920702319317521511535934265078908819699592977278731205792231245333868966486334352006880153993526894310320555033046380065847683605176400915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4884787547694011859339858359348797773701907537852587255268201222651419834508572167414122074677856141670994538932111690491216214923465239622843385091000079745024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-155273716069206460220324478281749448077467828588772125294753716269812520679969549518265256245024378272782310569609926440551048656411984952 : Int) * 4884787547694011859339858359348797773701907537852587255268201222651419834508572167414122074677856141670994538932111690491216214923465239622843385091000079745024 + (103976219564556803212147307728984239184473218019003236039827025518782574275857510153375361206658395420053067713185758768359873443947660564220041733 : Int) * 920702319317521511535934265078908819699592977278731205792231245333868966486334352006880153993526894310320555033046380065847683605176400915) * (1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240 : Int) = (-317164900150300434266359591384769191463319619789119402114708885335438878031629868310257004332414500566950195570429459525060768839532176908774813740458162284240507 : Int) * 920702319317521511535934265078908819699592977278731205792231245333868966486334352006880153993526894310320555033046380065847683605176400915 * 4884787547694011859339858359348797773701907537852587255268201222651419834508572167414122074677856141670994538932111690491216214923465239622843385091000079745024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P02LogY) * q11EdgeS003G039082P02LogP6) / ((1 : Rat) - (q11EdgeS003G039082P02LogY ^ 2))))) = N3.frac (-317164900150300434266359591384769191463319619789119402114708885335438878031629868310257004332414500566950195570429459525060768839532176908774813740458162284240507) (1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (928875161803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-317164900150300434266359591384769191463319619789119402114708885335438878031629868310257004332414500566950195570429459525060768839532176908774813740458162284240507 : Int) * 928875161803 + (1 : Int) * 1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240) * (1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240 : Int) = (-317164900148275788454739698171675649371891929170251837375164093473549711199205768566406443783145558626012650965368710592379295609895567819442800675118816632610427 : Int) * 1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240 * 928875161803 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P02LogY) * q11EdgeS003G039082P02LogP6) / ((1 : Rat) - (q11EdgeS003G039082P02LogY ^ 2))))) + ((q11EdgeS003G039082P02LogUp - q11EdgeS003G039082P02LogDown) / q11EdgeS003G039082P02LogDown)) = N3.frac (-317164900148275788454739698171675649371891929170251837375164093473549711199205768566406443783145558626012650965368710592379295609895567819442800675118816632610427) (1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G039082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (179352112375468689522347018084458078658603134352993592574907061645583785656528500028079700350854360060056009053121852954780411028436099744300337148669722624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-317164900148275788454739698171675649371891929170251837375164093473549711199205768566406443783145558626012650965368710592379295609895567819442800675118816632610427 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240) * (179352112375468689522347018084458078658603134352993592574907061645583785656528500028079700350854360060056009053121852954780411028436099744300337148669722624000000000000000000000 : Int) = (218387620107356849577211048060859666647517121881090748930443015824819845125200615868014081733497798461512302452560412825615437327298489595730862585064352565172656891498737948789 : Int) * 1880643205862194565845845468349287142875234402073246093278257470720796636285800284454436998750974614543332897488863000839118242745534117254794703260035030701834240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P02LogY) * q11EdgeS003G039082P02LogP6) / ((1 : Rat) - (q11EdgeS003G039082P02LogY ^ 2))))) + ((q11EdgeS003G039082P02LogUp - q11EdgeS003G039082P02LogDown) / q11EdgeS003G039082P02LogDown)) + ((q11EdgeS003G039082P02LogK : Rat) * L2.hi)) = N3.frac (218387620107356849577211048060859666647517121881090748930443015824819845125200615868014081733497798461512302452560412825615437327298489595730862585064352565172656891498737948789) (179352112375468689522347018084458078658603134352993592574907061645583785656528500028079700350854360060056009053121852954780411028436099744300337148669722624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (179352112375468689522347018084458078658603134352993592574907061645583785656528500028079700350854360060056009053121852954780411028436099744300337148669722624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1338817393839 : Int) * 179352112375468689522347018084458078658603134352993592574907061645583785656528500028079700350854360060056009053121852954780411028436099744300337148669722624000000000000000000000 ≤ (218387620107156129028157294364104134893016666080105585870906092115161572779788354165716435773199389806538743495743154083864024739287132079102397957849457000304294521339582097291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101492631471031161636961319832720786161884851867250281598501139960310477893366006716529988943038024542298593740024447320295830534553095748960373531596482945402679852015409954816 rfl
  have hInt115 : (218387620107156129028157294364104134893016666080105585870906092115161572779788354165716435773199389806538743495743154083864024739287132079102397957849457000304294521339582097291 : Int) * 1099511627776 < ((1338817393839 : Int)+1) * 179352112375468689522347018084458078658603134352993592574907061645583785656528500028079700350854360060056009053121852954780411028436099744300337148669722624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77859480904437527885385698251737292496718282485743310976405921685273307763162493311549711407816335517757415313097405634484580493883003995339963617073239678597320147984590045183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P02LogY) * q11EdgeS003G039082P02LogP6) / ((1 : Rat) - (q11EdgeS003G039082P02LogY ^ 2))))) + ((q11EdgeS003G039082P02LogK : Rat) * L2.lo))) = N3.frac (1338817393839) 1099511627776 := root129_rdn_cert (1338817393839 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (179352112375468689522347018084458078658603134352993592574907061645583785656528500028079700350854360060056009053121852954780411028436099744300337148669722624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1338817393841 : Int)-1) * 179352112375468689522347018084458078658603134352993592574907061645583785656528500028079700350854360060056009053121852954780411028436099744300337148669722624000000000000000000000 < (218387620107356849577211048060859666647517121881090748930443015824819845125200615868014081733497798461512302452560412825615437327298489595730862585064352565172656891498737948789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142835096713747655757266511071516078978420257530484077805489517522887882319826935749104259524608231332291236000163862157259985389773125689346888265182869098521578322656717963263 rfl
  have hInt119 : (218387620107356849577211048060859666647517121881090748930443015824819845125200615868014081733497798461512302452560412825615437327298489595730862585064352565172656891498737948789 : Int) * 1099511627776 ≤ (1338817393841 : Int) * 179352112375468689522347018084458078658603134352993592574907061645583785656528500028079700350854360060056009053121852954780411028436099744300337148669722624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36517015661721033765080507012941999680182876822509514769417544122695903336701564278975440826246128727764773052957990797520425638662974054953448883486853525478421677343282036736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P02LogY) * q11EdgeS003G039082P02LogP6) / ((1 : Rat) - (q11EdgeS003G039082P02LogY ^ 2))))) + ((q11EdgeS003G039082P02LogUp - q11EdgeS003G039082P02LogDown) / q11EdgeS003G039082P02LogDown)) + ((q11EdgeS003G039082P02LogK : Rat) * L2.hi))) = N3.frac (1338817393841) 1099511627776 := root129_rup_cert (1338817393841 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G039082P02LogPositive.lo = N3.frac (1338817393839) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G039082P02LogPositive.hi = N3.frac (1338817393841) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1338817393839 : Int) * 1099511627776 = (1338817393839 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P02LogY) * q11EdgeS003G039082P02LogP6) / ((1 : Rat) - (q11EdgeS003G039082P02LogY ^ 2))))) + ((q11EdgeS003G039082P02LogK : Rat) * L2.lo))) = q11EdgeS003G039082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1338817393841 : Int) * 1099511627776 = (1338817393841 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G039082P02LogY * q11EdgeS003G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P02LogY) * q11EdgeS003G039082P02LogP6) / ((1 : Rat) - (q11EdgeS003G039082P02LogY ^ 2))))) + ((q11EdgeS003G039082P02LogUp - q11EdgeS003G039082P02LogDown) / q11EdgeS003G039082P02LogDown)) + ((q11EdgeS003G039082P02LogK : Rat) * L2.hi))) = q11EdgeS003G039082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G039082P02LogValue : QI := ⟨((1338817393839 : Rat) / 1099511627776), ((1338817393841 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082P02LogValue_exact : logI q11EdgeS003G039082P02LogArgument = q11EdgeS003G039082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082P02LogArgument q11EdgeS003G039082P02LogK q11EdgeS003G039082P02LogPositive q11EdgeS003G039082P02LogValue q11EdgeS003G039082P02LogK_exact q11EdgeS003G039082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P02LogArgument = N3.frac (95123606079134991780484404940424871461357081) (28149506860782284146139968527831702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt7 : (0 : Int) * 28149506860782284146139968527831702025000000 < (95123606079134991780484404940424871461357081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95123606079134991780484404940424871461357080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P02LogPositive.lo = N3.frac (1338817393839) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G039082P02LogPositive.hi = N3.frac (1338817393841) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G039082P02LogValue.lo = N3.frac (1338817393839) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G039082P02LogValue.hi = N3.frac (1338817393841) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1338817393839 : Int) * 1099511627776 = (1338817393839 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G039082P02LogPositive.lo = q11EdgeS003G039082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1338817393841 : Int) * 1099511627776 = (1338817393841 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G039082P02LogPositive.hi = q11EdgeS003G039082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082P02AtanMagnitude : Rat := ((9333291802710757844741 : Rat) / 2830772015650000000000)
def q11EdgeS003G039082P02AtanReduced : Rat := ((2830772015650000000000 : Rat) / 9333291802710757844741)
def q11EdgeS003G039082P02AtanRatio : Rat := ((117046838817014244427 : Rat) / 2362584660381943022292)
def q11EdgeS003G039082P02AtanDown : Rat := ((54471851287 : Rat) / 1099511627776)
def q11EdgeS003G039082P02AtanUp : Rat := ((6808981411 : Rat) / 137438953472)
def q11EdgeS003G039082P02AtanIndex : Nat := 1
theorem q11EdgeS003G039082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082P02AtanArgument = q11EdgeS003G039082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082P02AtanArgument = N3.frac (9333291802710757844741) (2830772015650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (0 : Int) * 2830772015650000000000 ≤ (9333291802710757844741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9333291802710757844741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082P02AtanMagnitude = N3.frac (9333291802710757844741) (2830772015650000000000) := rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9333291802710757844741 : Int) * 2830772015650000000000 = (9333291802710757844741 : Int) * 2830772015650000000000 := rfl
  have hBridge11 : q11EdgeS003G039082P02AtanArgument = q11EdgeS003G039082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082P02AtanMagnitude = q11EdgeS003G039082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G039082P02AtanMagnitude = N3.frac (9333291802710757844741) (2830772015650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (1 : Int) * 2830772015650000000000 < (9333291802710757844741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6502519787060757844740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9333291802710757844741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9333291802710757844741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2830772015650000000000 * (9333291802710757844741 : Int) = (2830772015650000000000 : Int) * 1 * (9333291802710757844741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082P02AtanMagnitude) = N3.frac (2830772015650000000000) (9333291802710757844741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082P02AtanReduced = N3.frac (2830772015650000000000) (9333291802710757844741) := rfl
  have hInt14 : (9333291802710757844741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9333291802710757844741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2830772015650000000000 : Int) * 9333291802710757844741 = (2830772015650000000000 : Int) * 9333291802710757844741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082P02AtanMagnitude) = q11EdgeS003G039082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082P02AtanIndex_exact : atIdx q11EdgeS003G039082P02AtanReduced = q11EdgeS003G039082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G039082P02AtanReduced = N3.frac (2830772015650000000000) (9333291802710757844741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9333291802710757844741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9333291802710757844740 rfl
  have hInt12 : (1 : Int) * 9333291802710757844741 ≤ (2830772015650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13312884322489242155259 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9333291802710757844741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9333291802710757844740 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2830772015650000000000 : Int) * 8 < (3 : Int) * 9333291802710757844741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5353699282932273534222 rfl
  have hBridge25 : q11EdgeS003G039082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G039082P02AtanIndex]
theorem q11EdgeS003G039082P02AtanRatio_exact : (q11EdgeS003G039082P02AtanReduced - (q11EdgeS003G039082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082P02AtanReduced * ((q11EdgeS003G039082P02AtanIndex : Rat) / 4)) = q11EdgeS003G039082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G039082P02AtanReduced = N3.frac (2830772015650000000000) (9333291802710757844741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G039082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G039082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G039082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9333291802710757844741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37333167210843031378964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2830772015650000000000 : Int) * 4 - (1 : Int) * 9333291802710757844741) * (37333167210843031378964 : Int) = (1989796259889242155259 : Int) * 9333291802710757844741 * 4 := rfl
  have hBridge16 : (q11EdgeS003G039082P02AtanReduced - ((q11EdgeS003G039082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1989796259889242155259) (37333167210843031378964) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9333291802710757844741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9333291802710757844741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2830772015650000000000 : Int) * (1 : Int) * (9333291802710757844741 : Int) = (707693003912500000000 : Int) * 9333291802710757844741 * 4 := rfl
  have hBridge22 : (q11EdgeS003G039082P02AtanReduced * ((q11EdgeS003G039082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (707693003912500000000) (9333291802710757844741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9333291802710757844741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9333291802710757844741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9333291802710757844741 + (707693003912500000000 : Int) * 1) * (9333291802710757844741 : Int) = (10040984806623257844741 : Int) * 1 * 9333291802710757844741 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082P02AtanReduced * ((q11EdgeS003G039082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (10040984806623257844741) (9333291802710757844741) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37333167210843031378964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9333291802710757844741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2362584660381943022292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10040984806623257844741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1989796259889242155259 : Int) * 9333291802710757844741 * (2362584660381943022292 : Int) = (117046838817014244427 : Int) * 37333167210843031378964 * (10040984806623257844741 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P02AtanReduced - ((q11EdgeS003G039082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P02AtanReduced * ((q11EdgeS003G039082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (117046838817014244427) (2362584660381943022292) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082P02AtanRatio = N3.frac (117046838817014244427) (2362584660381943022292) := rfl
  have hInt35 : (2362584660381943022292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2362584660381943022292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (117046838817014244427 : Int) * 2362584660381943022292 = (117046838817014244427 : Int) * 2362584660381943022292 := rfl
  have hBridge38 : ((q11EdgeS003G039082P02AtanReduced - ((q11EdgeS003G039082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P02AtanReduced * ((q11EdgeS003G039082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082P02AtanDown_exact : rdn q11EdgeS003G039082P02AtanRatio = q11EdgeS003G039082P02AtanDown := by
  have hBridge1 : q11EdgeS003G039082P02AtanRatio = N3.frac (117046838817014244427) (2362584660381943022292) := rfl
  have hInt2 : 0 < (2362584660381943022292 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54471851287 : Int) * 2362584660381943022292 ≤ (117046838817014244427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457833163712356514548 rfl
  have hInt4 : (117046838817014244427 : Int) * 1099511627776 < ((54471851287 : Int)+1) * 2362584660381943022292 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1904751496669586507743 rfl
  have hBridge5 : (rdn q11EdgeS003G039082P02AtanRatio) = N3.frac (54471851287) 1099511627776 := root129_rdn_cert (54471851287 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54471851287 : Int) * 1099511627776 = (54471851287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082P02AtanRatio) = q11EdgeS003G039082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082P02AtanUp_exact : rup q11EdgeS003G039082P02AtanRatio = q11EdgeS003G039082P02AtanUp := by
  have hBridge1 : q11EdgeS003G039082P02AtanRatio = N3.frac (117046838817014244427) (2362584660381943022292) := rfl
  have hInt2 : 0 < (2362584660381943022292 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54471851288 : Int)-1) * 2362584660381943022292 < (117046838817014244427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457833163712356514547 rfl
  have hInt4 : (117046838817014244427 : Int) * 1099511627776 ≤ (54471851288 : Int) * 2362584660381943022292 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1904751496669586507744 rfl
  have hBridge5 : (rup q11EdgeS003G039082P02AtanRatio) = N3.frac (54471851288) 1099511627776 := root129_rup_cert (54471851288 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P02AtanUp = N3.frac (6808981411) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54471851288 : Int) * 137438953472 = (6808981411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082P02AtanRatio) = q11EdgeS003G039082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082P02AtanH0 : Rat := ((1277169479482916548009389387504644965687116273981273031895917904689530193148700156379591244214284480994440205978625578014659 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G039082P02AtanH1 : Rat := ((351919755870427031401964883781628041413367896438923126867764961577078994450996759228448535771593069 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G039082P02AtanH2 : Rat := ((174611788150687966615610111547796395858398148403952604186492530379960309859 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G039082P02AtanH3 : Rat := ((144413009778680041164595461756507865726721521506079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G039082P02AtanH4 : Rat := ((13271479372517223529760615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G039082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P02AtanP1 : Rat := ((2967182582633043556369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G039082P02AtanP2 : Rat := ((8804172478680898352611608073776311280464161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G039082P02AtanP3 : Rat := ((26123587233239152584771887414564687549618725215215106672487791409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G039082P02AtanP4 : Rat := ((77513453034362153557220941019517188371029444654044399862113699313719411240287605433921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G039082P02AtanP5 : Rat := ((229996567763303821490309388568121552027407475152333728658918292055194340106468050238559442118302399268192849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G039082P02AtanP6 : Rat := ((682441809932655643109628850519673974643803826805908326557384918767553521180103647307793186047755090611366125827478302154694205281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G039082P02AtanH6_exact : hsum (-q11EdgeS003G039082P02AtanDown ^ 2) 6 0 = q11EdgeS003G039082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54471851287 : Int) * (54471851287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2967182582633043556369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02AtanDown ^ 2) = (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) := pow_two q11EdgeS003G039082P02AtanDown
  have hBridge8 : (q11EdgeS003G039082P02AtanDown ^ 2) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P02AtanDown ^ 2)) = N3.frac (-2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082P02AtanH5_exact : hsum (-q11EdgeS003G039082P02AtanDown ^ 2) 5 1 = q11EdgeS003G039082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54471851287 : Int) * (54471851287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2967182582633043556369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02AtanDown ^ 2) = (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) := pow_two q11EdgeS003G039082P02AtanDown
  have hBridge8 : (q11EdgeS003G039082P02AtanDown ^ 2) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P02AtanDown ^ 2)) = N3.frac (-2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2967182582633043556369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH6)) = q11EdgeS003G039082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P02AtanDown ^ 2) 5 0 q11EdgeS003G039082P02AtanH6 q11EdgeS003G039082P02AtanH5 q11EdgeS003G039082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d4b35d7b2ee9ca39 : q11EdgeS003G039082P02AtanH4 = N3.frac (13271479372517223529760615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P02AtanH4_exact : hsum (-q11EdgeS003G039082P02AtanDown ^ 2) 4 2 = q11EdgeS003G039082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54471851287 : Int) * (54471851287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2967182582633043556369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02AtanDown ^ 2) = (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) := pow_two q11EdgeS003G039082P02AtanDown
  have hBridge8 : (q11EdgeS003G039082P02AtanDown ^ 2) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P02AtanDown ^ 2)) = N3.frac (-2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P02AtanH4 = N3.frac (13271479372517223529760615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4b35d7b2ee9ca39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2967182582633043556369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2967182582633043556369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH5) = N3.frac (-2967182582633043556369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2967182582633043556369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13271479372517223529760615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH5)) = N3.frac (13271479372517223529760615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13271479372517223529760615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13271479372517223529760615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH5)) = q11EdgeS003G039082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P02AtanDown ^ 2) 4 1 q11EdgeS003G039082P02AtanH5 q11EdgeS003G039082P02AtanH4 q11EdgeS003G039082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_85a9c3cf2d7fdba2 : q11EdgeS003G039082P02AtanH3 = N3.frac (144413009778680041164595461756507865726721521506079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P02AtanH3_exact : hsum (-q11EdgeS003G039082P02AtanDown ^ 2) 3 3 = q11EdgeS003G039082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54471851287 : Int) * (54471851287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2967182582633043556369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02AtanDown ^ 2) = (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) := pow_two q11EdgeS003G039082P02AtanDown
  have hBridge8 : (q11EdgeS003G039082P02AtanDown ^ 2) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P02AtanDown ^ 2)) = N3.frac (-2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P02AtanH3 = N3.frac (144413009778680041164595461756507865726721521506079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_85a9c3cf2d7fdba2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P02AtanH4 = N3.frac (13271479372517223529760615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4b35d7b2ee9ca39
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2967182582633043556369 : Int) * (13271479372517223529760615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-39378902439906819652762383200593317030828606935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH4) = N3.frac (-39378902439906819652762383200593317030828606935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-39378902439906819652762383200593317030828606935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144413009778680041164595461756507865726721521506079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH4)) = N3.frac (144413009778680041164595461756507865726721521506079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144413009778680041164595461756507865726721521506079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144413009778680041164595461756507865726721521506079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH4)) = q11EdgeS003G039082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P02AtanDown ^ 2) 3 2 q11EdgeS003G039082P02AtanH4 q11EdgeS003G039082P02AtanH3 q11EdgeS003G039082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5a8ca210961331ec : q11EdgeS003G039082P02AtanH2 = N3.frac (174611788150687966615610111547796395858398148403952604186492530379960309859) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P02AtanH2_exact : hsum (-q11EdgeS003G039082P02AtanDown ^ 2) 2 4 = q11EdgeS003G039082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54471851287 : Int) * (54471851287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2967182582633043556369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02AtanDown ^ 2) = (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) := pow_two q11EdgeS003G039082P02AtanDown
  have hBridge8 : (q11EdgeS003G039082P02AtanDown ^ 2) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P02AtanDown ^ 2)) = N3.frac (-2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P02AtanH2 = N3.frac (174611788150687966615610111547796395858398148403952604186492530379960309859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a8ca210961331ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P02AtanH3 = N3.frac (144413009778680041164595461756507865726721521506079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_85a9c3cf2d7fdba2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2967182582633043556369 : Int) * (144413009778680041164595461756507865726721521506079 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-61214252474416402627268205150507441704551477346734533509296709601809593 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH3) = N3.frac (-61214252474416402627268205150507441704551477346734533509296709601809593) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-61214252474416402627268205150507441704551477346734533509296709601809593 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174611788150687966615610111547796395858398148403952604186492530379960309859 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH3)) = N3.frac (174611788150687966615610111547796395858398148403952604186492530379960309859) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174611788150687966615610111547796395858398148403952604186492530379960309859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174611788150687966615610111547796395858398148403952604186492530379960309859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH3)) = q11EdgeS003G039082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P02AtanDown ^ 2) 2 3 q11EdgeS003G039082P02AtanH3 q11EdgeS003G039082P02AtanH2 q11EdgeS003G039082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_74cb6a34643ad3a3 : q11EdgeS003G039082P02AtanH1 = N3.frac (351919755870427031401964883781628041413367896438923126867764961577078994450996759228448535771593069) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P02AtanH1_exact : hsum (-q11EdgeS003G039082P02AtanDown ^ 2) 1 5 = q11EdgeS003G039082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54471851287 : Int) * (54471851287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2967182582633043556369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02AtanDown ^ 2) = (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) := pow_two q11EdgeS003G039082P02AtanDown
  have hBridge8 : (q11EdgeS003G039082P02AtanDown ^ 2) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P02AtanDown ^ 2)) = N3.frac (-2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P02AtanH1 = N3.frac (351919755870427031401964883781628041413367896438923126867764961577078994450996759228448535771593069) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74cb6a34643ad3a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P02AtanH2 = N3.frac (174611788150687966615610111547796395858398148403952604186492530379960309859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a8ca210961331ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2967182582633043556369 : Int) * (174611788150687966615610111547796395858398148403952604186492530379960309859 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-518105056523132193213697736348057496078349749924580173496903713587260302808931525340208572941971 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH2) = N3.frac (-518105056523132193213697736348057496078349749924580173496903713587260302808931525340208572941971) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-518105056523132193213697736348057496078349749924580173496903713587260302808931525340208572941971 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351919755870427031401964883781628041413367896438923126867764961577078994450996759228448535771593069 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH2)) = N3.frac (351919755870427031401964883781628041413367896438923126867764961577078994450996759228448535771593069) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351919755870427031401964883781628041413367896438923126867764961577078994450996759228448535771593069 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351919755870427031401964883781628041413367896438923126867764961577078994450996759228448535771593069 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH2)) = q11EdgeS003G039082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P02AtanDown ^ 2) 1 4 q11EdgeS003G039082P02AtanH2 q11EdgeS003G039082P02AtanH1 q11EdgeS003G039082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_024f585a952fb127 : q11EdgeS003G039082P02AtanH0 = N3.frac (1277169479482916548009389387504644965687116273981273031895917904689530193148700156379591244214284480994440205978625578014659) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P02AtanH0_exact : hsum (-q11EdgeS003G039082P02AtanDown ^ 2) 0 6 = q11EdgeS003G039082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54471851287 : Int) * (54471851287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2967182582633043556369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P02AtanDown ^ 2) = (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) := pow_two q11EdgeS003G039082P02AtanDown
  have hBridge8 : (q11EdgeS003G039082P02AtanDown ^ 2) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P02AtanDown ^ 2)) = N3.frac (-2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P02AtanH0 = N3.frac (1277169479482916548009389387504644965687116273981273031895917904689530193148700156379591244214284480994440205978625578014659) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_024f585a952fb127
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P02AtanH1 = N3.frac (351919755870427031401964883781628041413367896438923126867764961577078994450996759228448535771593069) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74cb6a34643ad3a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2967182582633043556369 : Int) * (351919755870427031401964883781628041413367896438923126867764961577078994450996759228448535771593069 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1044210170103203870290602636845912106088093469192606955258476798090379749636234962083205659383745566331864147884431206461 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH1) = N3.frac (-1044210170103203870290602636845912106088093469192606955258476798090379749636234962083205659383745566331864147884431206461) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1044210170103203870290602636845912106088093469192606955258476798090379749636234962083205659383745566331864147884431206461 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277169479482916548009389387504644965687116273981273031895917904689530193148700156379591244214284480994440205978625578014659 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH1)) = N3.frac (1277169479482916548009389387504644965687116273981273031895917904689530193148700156379591244214284480994440205978625578014659) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277169479482916548009389387504644965687116273981273031895917904689530193148700156379591244214284480994440205978625578014659 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277169479482916548009389387504644965687116273981273031895917904689530193148700156379591244214284480994440205978625578014659 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P02AtanDown ^ 2)) * q11EdgeS003G039082P02AtanH1)) = q11EdgeS003G039082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P02AtanDown ^ 2) 0 5 q11EdgeS003G039082P02AtanH1 q11EdgeS003G039082P02AtanH0 q11EdgeS003G039082P02AtanH1_exact hBridge33
theorem q11EdgeS003G039082P02AtanP0_exact : (q11EdgeS003G039082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G039082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bb1336043a846826 : q11EdgeS003G039082P02AtanP1 = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P02AtanP1_exact : (q11EdgeS003G039082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G039082P02AtanP1 = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb1336043a846826
  have hBridge2 : q11EdgeS003G039082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54471851287 : Int) * (54471851287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2967182582633043556369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P02AtanDown ^ 2) = (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) := pow_two q11EdgeS003G039082P02AtanDown
  have hBridge10 : (q11EdgeS003G039082P02AtanDown ^ 2) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2967182582633043556369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2967182582633043556369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P02AtanP0 * (q11EdgeS003G039082P02AtanDown ^ 2)) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2967182582633043556369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2967182582633043556369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P02AtanP0 * (q11EdgeS003G039082P02AtanDown ^ 2)) = q11EdgeS003G039082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P02AtanDown ^ 2) 0 q11EdgeS003G039082P02AtanP0 q11EdgeS003G039082P02AtanP1 q11EdgeS003G039082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_60798352704d8732 : q11EdgeS003G039082P02AtanP2 = N3.frac (8804172478680898352611608073776311280464161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P02AtanP2_exact : (q11EdgeS003G039082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G039082P02AtanP2 = N3.frac (8804172478680898352611608073776311280464161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60798352704d8732
  have hBridge2 : q11EdgeS003G039082P02AtanP1 = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb1336043a846826
  have hBridge3 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54471851287 : Int) * (54471851287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2967182582633043556369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P02AtanDown ^ 2) = (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) := pow_two q11EdgeS003G039082P02AtanDown
  have hBridge10 : (q11EdgeS003G039082P02AtanDown ^ 2) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2967182582633043556369 : Int) * (2967182582633043556369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8804172478680898352611608073776311280464161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P02AtanP1 * (q11EdgeS003G039082P02AtanDown ^ 2)) = N3.frac (8804172478680898352611608073776311280464161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8804172478680898352611608073776311280464161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8804172478680898352611608073776311280464161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P02AtanP1 * (q11EdgeS003G039082P02AtanDown ^ 2)) = q11EdgeS003G039082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P02AtanDown ^ 2) 1 q11EdgeS003G039082P02AtanP1 q11EdgeS003G039082P02AtanP2 q11EdgeS003G039082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b317da26ba4ff8f2 : q11EdgeS003G039082P02AtanP3 = N3.frac (26123587233239152584771887414564687549618725215215106672487791409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P02AtanP3_exact : (q11EdgeS003G039082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G039082P02AtanP3 = N3.frac (26123587233239152584771887414564687549618725215215106672487791409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b317da26ba4ff8f2
  have hBridge2 : q11EdgeS003G039082P02AtanP2 = N3.frac (8804172478680898352611608073776311280464161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60798352704d8732
  have hBridge3 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54471851287 : Int) * (54471851287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2967182582633043556369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P02AtanDown ^ 2) = (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) := pow_two q11EdgeS003G039082P02AtanDown
  have hBridge10 : (q11EdgeS003G039082P02AtanDown ^ 2) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8804172478680898352611608073776311280464161 : Int) * (2967182582633043556369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (26123587233239152584771887414564687549618725215215106672487791409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P02AtanP2 * (q11EdgeS003G039082P02AtanDown ^ 2)) = N3.frac (26123587233239152584771887414564687549618725215215106672487791409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26123587233239152584771887414564687549618725215215106672487791409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (26123587233239152584771887414564687549618725215215106672487791409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P02AtanP2 * (q11EdgeS003G039082P02AtanDown ^ 2)) = q11EdgeS003G039082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P02AtanDown ^ 2) 2 q11EdgeS003G039082P02AtanP2 q11EdgeS003G039082P02AtanP3 q11EdgeS003G039082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_605861d11bd3628b : q11EdgeS003G039082P02AtanP4 = N3.frac (77513453034362153557220941019517188371029444654044399862113699313719411240287605433921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P02AtanP4_exact : (q11EdgeS003G039082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G039082P02AtanP4 = N3.frac (77513453034362153557220941019517188371029444654044399862113699313719411240287605433921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_605861d11bd3628b
  have hBridge2 : q11EdgeS003G039082P02AtanP3 = N3.frac (26123587233239152584771887414564687549618725215215106672487791409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b317da26ba4ff8f2
  have hBridge3 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54471851287 : Int) * (54471851287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2967182582633043556369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P02AtanDown ^ 2) = (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) := pow_two q11EdgeS003G039082P02AtanDown
  have hBridge10 : (q11EdgeS003G039082P02AtanDown ^ 2) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26123587233239152584771887414564687549618725215215106672487791409 : Int) * (2967182582633043556369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (77513453034362153557220941019517188371029444654044399862113699313719411240287605433921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P02AtanP3 * (q11EdgeS003G039082P02AtanDown ^ 2)) = N3.frac (77513453034362153557220941019517188371029444654044399862113699313719411240287605433921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77513453034362153557220941019517188371029444654044399862113699313719411240287605433921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (77513453034362153557220941019517188371029444654044399862113699313719411240287605433921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P02AtanP3 * (q11EdgeS003G039082P02AtanDown ^ 2)) = q11EdgeS003G039082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P02AtanDown ^ 2) 3 q11EdgeS003G039082P02AtanP3 q11EdgeS003G039082P02AtanP4 q11EdgeS003G039082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_08d1fa0cf41fb52d : q11EdgeS003G039082P02AtanP5 = N3.frac (229996567763303821490309388568121552027407475152333728658918292055194340106468050238559442118302399268192849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P02AtanP5_exact : (q11EdgeS003G039082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G039082P02AtanP5 = N3.frac (229996567763303821490309388568121552027407475152333728658918292055194340106468050238559442118302399268192849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08d1fa0cf41fb52d
  have hBridge2 : q11EdgeS003G039082P02AtanP4 = N3.frac (77513453034362153557220941019517188371029444654044399862113699313719411240287605433921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_605861d11bd3628b
  have hBridge3 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54471851287 : Int) * (54471851287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2967182582633043556369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P02AtanDown ^ 2) = (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) := pow_two q11EdgeS003G039082P02AtanDown
  have hBridge10 : (q11EdgeS003G039082P02AtanDown ^ 2) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77513453034362153557220941019517188371029444654044399862113699313719411240287605433921 : Int) * (2967182582633043556369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (229996567763303821490309388568121552027407475152333728658918292055194340106468050238559442118302399268192849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P02AtanP4 * (q11EdgeS003G039082P02AtanDown ^ 2)) = N3.frac (229996567763303821490309388568121552027407475152333728658918292055194340106468050238559442118302399268192849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (229996567763303821490309388568121552027407475152333728658918292055194340106468050238559442118302399268192849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (229996567763303821490309388568121552027407475152333728658918292055194340106468050238559442118302399268192849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P02AtanP4 * (q11EdgeS003G039082P02AtanDown ^ 2)) = q11EdgeS003G039082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P02AtanDown ^ 2) 4 q11EdgeS003G039082P02AtanP4 q11EdgeS003G039082P02AtanP5 q11EdgeS003G039082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d51aa9645919d9c4 : q11EdgeS003G039082P02AtanP6 = N3.frac (682441809932655643109628850519673974643803826805908326557384918767553521180103647307793186047755090611366125827478302154694205281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P02AtanP6_exact : (q11EdgeS003G039082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G039082P02AtanP6 = N3.frac (682441809932655643109628850519673974643803826805908326557384918767553521180103647307793186047755090611366125827478302154694205281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d51aa9645919d9c4
  have hBridge2 : q11EdgeS003G039082P02AtanP5 = N3.frac (229996567763303821490309388568121552027407475152333728658918292055194340106468050238559442118302399268192849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08d1fa0cf41fb52d
  have hBridge3 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54471851287 : Int) * (54471851287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2967182582633043556369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P02AtanDown ^ 2) = (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanDown) := pow_two q11EdgeS003G039082P02AtanDown
  have hBridge10 : (q11EdgeS003G039082P02AtanDown ^ 2) = N3.frac (2967182582633043556369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (229996567763303821490309388568121552027407475152333728658918292055194340106468050238559442118302399268192849 : Int) * (2967182582633043556369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (682441809932655643109628850519673974643803826805908326557384918767553521180103647307793186047755090611366125827478302154694205281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P02AtanP5 * (q11EdgeS003G039082P02AtanDown ^ 2)) = N3.frac (682441809932655643109628850519673974643803826805908326557384918767553521180103647307793186047755090611366125827478302154694205281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (682441809932655643109628850519673974643803826805908326557384918767553521180103647307793186047755090611366125827478302154694205281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (682441809932655643109628850519673974643803826805908326557384918767553521180103647307793186047755090611366125827478302154694205281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P02AtanP5 * (q11EdgeS003G039082P02AtanDown ^ 2)) = q11EdgeS003G039082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P02AtanDown ^ 2) 5 q11EdgeS003G039082P02AtanP5 q11EdgeS003G039082P02AtanP6 q11EdgeS003G039082P02AtanP5_exact hBridge19
def q11EdgeS003G039082P02AtanSeries : QI := ⟨((1093361236573921445470940101066856644034542725106423235439180636779236427604918018025383488476765625081515710469350434508027039079792303710300131842862490496039 : Rat) / (6435 * 2 ^ 520)), ((1093361236594009934194353605931707521892820243723624544863505667410228254057122212220211899512692308057173544383550111029543353502015125691653226795817693959129 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G039082P02AtanShifted : QI := ⟨((620300688189258382770213618528686351990289456885071505178963250025520890656965220787810271108045085814998328920823939984123403051118579296551189640529297705131976832037522807 : Rat) / (613689422607421875 * 2 ^ 520)), ((620300688191174170349520075839152293550480234688424821941644624269010537259753913887279206256388229246763551966350076056548789116222777876608522151070582272585734487377080969 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G039082P02AtanPositive : QI := ⟨((2688466880160325391075189728141618914582295881587564686328038565255649056195203465056807357700738535251333137461914651716341098806596092895834873845874409747912111188643777911 : Rat) / (613689422607421875 * 2 ^ 520)), ((2688466880162241178665028319732990692609254097240460803362976985282282263758154648133125603339013719063435282029499384414399462777880716004364362879352080567514953381502153353 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G039082P02AtanValue : QI := ⟨((1403324585875 : Rat) / 1099511627776), ((1403324585877 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1c63fba94fcc213c : q11EdgeS003G039082P02AtanSeries.lo = N3.frac (1093361236573921445470940101066856644034542725106423235439180636779236427604918018025383488476765625081515710469350434508027039079792303710300131842862490496039) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e797e03c9fe96c05 : q11EdgeS003G039082P02AtanSeries.hi = N3.frac (1093361236594009934194353605931707521892820243723624544863505667410228254057122212220211899512692308057173544383550111029543353502015125691653226795817693959129) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P02AtanSeries_exact : atser q11EdgeS003G039082P02AtanRatio = q11EdgeS003G039082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082P02AtanRatio q11EdgeS003G039082P02AtanDown q11EdgeS003G039082P02AtanUp q11EdgeS003G039082P02AtanH0 q11EdgeS003G039082P02AtanP6 q11EdgeS003G039082P02AtanSeries
    q11EdgeS003G039082P02AtanDown_exact q11EdgeS003G039082P02AtanUp_exact q11EdgeS003G039082P02AtanH0_exact q11EdgeS003G039082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P02AtanDown = N3.frac (54471851287) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082P02AtanUp = N3.frac (6808981411) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G039082P02AtanH0 = N3.frac (1277169479482916548009389387504644965687116273981273031895917904689530193148700156379591244214284480994440205978625578014659) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_024f585a952fb127
  have hBridge7 : q11EdgeS003G039082P02AtanP6 = N3.frac (682441809932655643109628850519673974643803826805908326557384918767553521180103647307793186047755090611366125827478302154694205281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d51aa9645919d9c4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (54471851287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54471851287 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G039082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (54471851287 : Int) * (1277169479482916548009389387504644965687116273981273031895917904689530193148700156379591244214284480994440205978625578014659 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (69569785954688627860198854595829036592641815448185452016378047766608728587092381195662738576687803409841124773881340786268921754016133 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanH0) = N3.frac (69569785954688627860198854595829036592641815448185452016378047766608728587092381195662738576687803409841124773881340786268921754016133) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (54471851287 : Int) * (682441809932655643109628850519673974643803826805908326557384918767553521180103647307793186047755090611366125827478302154694205281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (37173868782682737676449048983272433414521490849772942577188903966722750726535810619396408346545238575979545517983727893189754419027282046647 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanP6) = N3.frac (37173868782682737676449048983272433414521490849772942577188903966722750726535810619396408346545238575979545517983727893189754419027282046647) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (37173868782682737676449048983272433414521490849772942577188903966722750726535810619396408346545238575979545517983727893189754419027282046647 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (37173868782682737676449048983272433414521490849772942577188903966722750726535810619396408346545238575979545517983727893189754419027282046647 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanP6) / (13 : Rat)) = N3.frac (37173868782682737676449048983272433414521490849772942577188903966722750726535810619396408346545238575979545517983727893189754419027282046647) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((69569785954688627860198854595829036592641815448185452016378047766608728587092381195662738576687803409841124773881340786268921754016133 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (37173868782682737676449048983272433414521490849772942577188903966722750726535810619396408346545238575979545517983727893189754419027282046647 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1093361236573921445470940101066856644034542725106423235439180636779236427604918018025383488476765625081515710469350434508027039079792303710300131842862490496039 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanH0) - ((q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanP6) / (13 : Rat))) = N3.frac (1093361236573921445470940101066856644034542725106423235439180636779236427604918018025383488476765625081515710469350434508027039079792303710300131842862490496039) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((69569785954688627860198854595829036592641815448185452016378047766608728587092381195662738576687803409841124773881340786268921754016133 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (37173868782682737676449048983272433414521490849772942577188903966722750726535810619396408346545238575979545517983727893189754419027282046647 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1093361236573921482273070195922766943719101218546132315815456578054449579021932945080906707747218138283959973549136624727777101883682917968157006679871716676569 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanH0) + ((q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanP6) / (13 : Rat))) = N3.frac (1093361236573921482273070195922766943719101218546132315815456578054449579021932945080906707747218138283959973549136624727777101883682917968157006679871716676569) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6808981411 : Int) * 1099511627776 - (54471851287 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G039082P02AtanUp - q11EdgeS003G039082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1093361236573921482273070195922766943719101218546132315815456578054449579021932945080906707747218138283959973549136624727777101883682917968157006679871716676569 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1093361236594009934194353605931707521892820243723624544863505667410228254057122212220211899512692308057173544383550111029543353502015125691653226795817693959129 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanH0) + ((q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P02AtanUp - q11EdgeS003G039082P02AtanDown)) = N3.frac (1093361236594009934194353605931707521892820243723624544863505667410228254057122212220211899512692308057173544383550111029543353502015125691653226795817693959129) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G039082P02AtanSeries.lo = N3.frac (1093361236573921445470940101066856644034542725106423235439180636779236427604918018025383488476765625081515710469350434508027039079792303710300131842862490496039) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c63fba94fcc213c
  have hBridge52 : q11EdgeS003G039082P02AtanSeries.hi = N3.frac (1093361236594009934194353605931707521892820243723624544863505667410228254057122212220211899512692308057173544383550111029543353502015125691653226795817693959129) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e797e03c9fe96c05
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1093361236573921445470940101066856644034542725106423235439180636779236427604918018025383488476765625081515710469350434508027039079792303710300131842862490496039 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1093361236573921445470940101066856644034542725106423235439180636779236427604918018025383488476765625081515710469350434508027039079792303710300131842862490496039 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanH0) - ((q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanP6) / (13 : Rat))) = q11EdgeS003G039082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1093361236594009934194353605931707521892820243723624544863505667410228254057122212220211899512692308057173544383550111029543353502015125691653226795817693959129 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1093361236594009934194353605931707521892820243723624544863505667410228254057122212220211899512692308057173544383550111029543353502015125691653226795817693959129 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanH0) + ((q11EdgeS003G039082P02AtanDown * q11EdgeS003G039082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P02AtanUp - q11EdgeS003G039082P02AtanDown)) = q11EdgeS003G039082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0291422e1cce8e07 : q11EdgeS003G039082P02AtanShifted.lo = N3.frac (620300688189258382770213618528686351990289456885071505178963250025520890656965220787810271108045085814998328920823939984123403051118579296551189640529297705131976832037522807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28a20a909ebcde6f : q11EdgeS003G039082P02AtanShifted.hi = N3.frac (620300688191174170349520075839152293550480234688424821941644624269010537259753913887279206256388229246763551966350076056548789116222777876608522151070582272585734487377080969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P02AtanShifted_exact : atanS q11EdgeS003G039082P02AtanReduced = q11EdgeS003G039082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082P02AtanReduced q11EdgeS003G039082P02AtanRatio q11EdgeS003G039082P02AtanIndex q11EdgeS003G039082P02AtanSeries q11EdgeS003G039082P02AtanShifted
    q11EdgeS003G039082P02AtanIndex_exact q11EdgeS003G039082P02AtanRatio_exact q11EdgeS003G039082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G039082P02AtanSeries.lo = N3.frac (1093361236573921445470940101066856644034542725106423235439180636779236427604918018025383488476765625081515710469350434508027039079792303710300131842862490496039) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c63fba94fcc213c
  have hBridge9 : q11EdgeS003G039082P02AtanSeries.hi = N3.frac (1093361236594009934194353605931707521892820243723624544863505667410228254057122212220211899512692308057173544383550111029543353502015125691653226795817693959129) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e797e03c9fe96c05
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1093361236573921445470940101066856644034542725106423235439180636779236427604918018025383488476765625081515710469350434508027039079792303710300131842862490496039 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (620300688189258382770213618528686351990289456885071505178963250025520890656965220787810271108045085814998328920823939984123403051118579296551189640529297705131976832037522807 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G039082P02AtanSeries.lo) = N3.frac (620300688189258382770213618528686351990289456885071505178963250025520890656965220787810271108045085814998328920823939984123403051118579296551189640529297705131976832037522807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1093361236594009934194353605931707521892820243723624544863505667410228254057122212220211899512692308057173544383550111029543353502015125691653226795817693959129 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (620300688191174170349520075839152293550480234688424821941644624269010537259753913887279206256388229246763551966350076056548789116222777876608522151070582272585734487377080969 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G039082P02AtanSeries.hi) = N3.frac (620300688191174170349520075839152293550480234688424821941644624269010537259753913887279206256388229246763551966350076056548789116222777876608522151070582272585734487377080969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G039082P02AtanShifted.lo = N3.frac (620300688189258382770213618528686351990289456885071505178963250025520890656965220787810271108045085814998328920823939984123403051118579296551189640529297705131976832037522807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0291422e1cce8e07
  have hBridge21 : q11EdgeS003G039082P02AtanShifted.hi = N3.frac (620300688191174170349520075839152293550480234688424821941644624269010537259753913887279206256388229246763551966350076056548789116222777876608522151070582272585734487377080969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28a20a909ebcde6f
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (620300688189258382770213618528686351990289456885071505178963250025520890656965220787810271108045085814998328920823939984123403051118579296551189640529297705131976832037522807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (620300688189258382770213618528686351990289456885071505178963250025520890656965220787810271108045085814998328920823939984123403051118579296551189640529297705131976832037522807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G039082P02AtanSeries.lo) = q11EdgeS003G039082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (620300688191174170349520075839152293550480234688424821941644624269010537259753913887279206256388229246763551966350076056548789116222777876608522151070582272585734487377080969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (620300688191174170349520075839152293550480234688424821941644624269010537259753913887279206256388229246763551966350076056548789116222777876608522151070582272585734487377080969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G039082P02AtanSeries.hi) = q11EdgeS003G039082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G039082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2304b57d37d8d3d7 : q11EdgeS003G039082P02AtanPositive.lo = N3.frac (2688466880160325391075189728141618914582295881587564686328038565255649056195203465056807357700738535251333137461914651716341098806596092895834873845874409747912111188643777911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65b558a95d77a360 : q11EdgeS003G039082P02AtanPositive.hi = N3.frac (2688466880162241178665028319732990692609254097240460803362976985282282263758154648133125603339013719063435282029499384414399462777880716004364362879352080567514953381502153353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P02AtanPositive_exact : atanP q11EdgeS003G039082P02AtanMagnitude = q11EdgeS003G039082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082P02AtanMagnitude q11EdgeS003G039082P02AtanReduced q11EdgeS003G039082P02AtanShifted q11EdgeS003G039082P02AtanPositive
    q11EdgeS003G039082P02AtanReduced_exact q11EdgeS003G039082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P02AtanMagnitude = N3.frac (9333291802710757844741) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (1 : Int) * 2830772015650000000000 < (9333291802710757844741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6502519787060757844740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082P02AtanShifted.lo = N3.frac (620300688189258382770213618528686351990289456885071505178963250025520890656965220787810271108045085814998328920823939984123403051118579296551189640529297705131976832037522807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0291422e1cce8e07
  have hBridge24 : q11EdgeS003G039082P02AtanShifted.hi = N3.frac (620300688191174170349520075839152293550480234688424821941644624269010537259753913887279206256388229246763551966350076056548789116222777876608522151070582272585734487377080969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28a20a909ebcde6f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (620300688191174170349520075839152293550480234688424821941644624269010537259753913887279206256388229246763551966350076056548789116222777876608522151070582272585734487377080969 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2688466880160325391075189728141618914582295881587564686328038565255649056195203465056807357700738535251333137461914651716341098806596092895834873845874409747912111188643777911 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P02AtanShifted.hi) = N3.frac (2688466880160325391075189728141618914582295881587564686328038565255649056195203465056807357700738535251333137461914651716341098806596092895834873845874409747912111188643777911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (620300688189258382770213618528686351990289456885071505178963250025520890656965220787810271108045085814998328920823939984123403051118579296551189640529297705131976832037522807 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2688466880162241178665028319732990692609254097240460803362976985282282263758154648133125603339013719063435282029499384414399462777880716004364362879352080567514953381502153353 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P02AtanShifted.lo) = N3.frac (2688466880162241178665028319732990692609254097240460803362976985282282263758154648133125603339013719063435282029499384414399462777880716004364362879352080567514953381502153353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082P02AtanPositive.lo = N3.frac (2688466880160325391075189728141618914582295881587564686328038565255649056195203465056807357700738535251333137461914651716341098806596092895834873845874409747912111188643777911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2304b57d37d8d3d7
  have hBridge46 : q11EdgeS003G039082P02AtanPositive.hi = N3.frac (2688466880162241178665028319732990692609254097240460803362976985282282263758154648133125603339013719063435282029499384414399462777880716004364362879352080567514953381502153353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65b558a95d77a360
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2688466880160325391075189728141618914582295881587564686328038565255649056195203465056807357700738535251333137461914651716341098806596092895834873845874409747912111188643777911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2688466880160325391075189728141618914582295881587564686328038565255649056195203465056807357700738535251333137461914651716341098806596092895834873845874409747912111188643777911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P02AtanShifted.hi) = q11EdgeS003G039082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2688466880162241178665028319732990692609254097240460803362976985282282263758154648133125603339013719063435282029499384414399462777880716004364362879352080567514953381502153353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2688466880162241178665028319732990692609254097240460803362976985282282263758154648133125603339013719063435282029499384414399462777880716004364362879352080567514953381502153353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P02AtanShifted.lo) = q11EdgeS003G039082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082P02AtanValue_exact : atanI q11EdgeS003G039082P02AtanArgument = q11EdgeS003G039082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082P02AtanArgument q11EdgeS003G039082P02AtanMagnitude q11EdgeS003G039082P02AtanPositive q11EdgeS003G039082P02AtanValue
    q11EdgeS003G039082P02AtanMagnitude_exact q11EdgeS003G039082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P02AtanArgument = N3.frac (9333291802710757844741) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (0 : Int) * 2830772015650000000000 ≤ (9333291802710757844741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9333291802710757844741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P02AtanPositive.lo = N3.frac (2688466880160325391075189728141618914582295881587564686328038565255649056195203465056807357700738535251333137461914651716341098806596092895834873845874409747912111188643777911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2304b57d37d8d3d7
  have hBridge10 : q11EdgeS003G039082P02AtanPositive.hi = N3.frac (2688466880162241178665028319732990692609254097240460803362976985282282263758154648133125603339013719063435282029499384414399462777880716004364362879352080567514953381502153353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65b558a95d77a360
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1403324585875 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2688466880160325391075189728141618914582295881587564686328038565255649056195203465056807357700738535251333137461914651716341098806596092895834873845874409747912111188643777911 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 528914675528056768136178193659242839433647325667811299362895243951474342108216592141558141549029258065173024242073964112085852429634277992949708831263190410422456737842855936 rfl
  have hInt13 : (2688466880160325391075189728141618914582295881587564686328038565255649056195203465056807357700738535251333137461914651716341098806596092895834873845874409747912111188643777911 : Int) * 1099511627776 < ((1403324585875 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1577512180653110525217309376249317215017761830960900892669602751418387755878191483925826162862690067061422556994010941582345452157642972436867198672500265589577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS003G039082P02AtanPositive.lo) = N3.frac (1403324585875) 1099511627776 := root129_rdn_cert (1403324585875 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1403324585877 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2688466880162241178665028319732990692609254097240460803362976985282282263758154648133125603339013719063435282029499384414399462777880716004364362879352080567514953381502153353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 528918550723379152515140518958860087434490418754043974735472569018141538789466014822733279407343834824142536653993143136282223700280624459707602338116803716188161206206332927 rfl
  have hInt17 : (2688466880162241178665028319732990692609254097240460803362976985282282263758154648133125603339013719063435282029499384414399462777880716004364362879352080567514953381502153353 : Int) * 1099511627776 ≤ (1403324585877 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1577508305457788140838347050949699967016918737874668217297025426351720559196942061244651025004375490302453044582091762558149080886996625970109305165646652283811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS003G039082P02AtanPositive.hi) = N3.frac (1403324585877) 1099511627776 := root129_rup_cert (1403324585877 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082P02AtanValue.lo = N3.frac (1403324585875) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G039082P02AtanValue.hi = N3.frac (1403324585877) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1403324585875 : Int) * 1099511627776 = (1403324585875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082P02AtanPositive.lo) = q11EdgeS003G039082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1403324585877 : Int) * 1099511627776 = (1403324585877 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082P02AtanPositive.hi) = q11EdgeS003G039082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082P02 : EV := ⟨⟨((-7875472443 : Rat) / 1099511627776), ((-984434055 : Rat) / 137438953472)⟩, ⟨((1338817393839 : Rat) / 2199023255552), ((1338817393841 : Rat) / 2199023255552)⟩, ⟨((1403324585875 : Rat) / 1099511627776), ((1403324585877 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G039082P02AtU_exact : edge q11EdgeS003G039082P02U q11EdgeS003G039082Y = q11EdgeS003G039082P02 := by
  refine q11Edge082_exact q11EdgeS003G039082P02U q11EdgeS003G039082Y q11EdgeS003G039082P02LogArgument q11EdgeS003G039082P02AtanArgument q11EdgeS003G039082P02LogValue q11EdgeS003G039082P02AtanValue q11EdgeS003G039082P02
    q11EdgeS003G039082P02LogArgument_exact q11EdgeS003G039082P02AtanArgument_exact q11EdgeS003G039082P02LogValue_exact q11EdgeS003G039082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P02U = N3.frac (9333291802710757844741) (5305610884788130045000) := rfl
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
  have hInt18 : (0 : Int) * 5305610884788130045000 ≤ (9333291802710757844741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9333291802710757844741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082P02LogValue.lo = N3.frac (1338817393839) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G039082P02LogValue.hi = N3.frac (1338817393841) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1338817393839 : Int) * (2199023255552 : Int) = (1338817393839 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P02LogValue.lo) = N3.frac (1338817393839) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1338817393841 : Int) * (2199023255552 : Int) = (1338817393841 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P02LogValue.hi) = N3.frac (1338817393841) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082P02AtanValue.lo = N3.frac (1403324585875) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G039082P02AtanValue.hi = N3.frac (1403324585877) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1338817393839 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-860205861713 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P02LogValue.lo) - (1 : Rat)) = N3.frac (-860205861713) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9333291802710757844741 : Int) * (-860205861713 : Int) * (11667161720558920925322244259840000 : Int) = (-8028552317769686641130706570301333 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P02LogValue.lo) - (1 : Rat))) = N3.frac (-8028552317769686641130706570301333) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (1403324585875 : Int) * (9114970094186656972908003328 : Int) = (6207018697763398857724609375 : Int) * 1061122176957626009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082P02AtanValue.lo) = N3.frac (6207018697763398857724609375) (9114970094186656972908003328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8028552317769686641130706570301333 : Int) * 9114970094186656972908003328 + (6207018697763398857724609375 : Int) * 11667161720558920925322244259840000) * (11667161720558920925322244259840000 : Int) = (-83568384632536103243206570301333 : Int) * 11667161720558920925322244259840000 * 9114970094186656972908003328 := rfl
  have hBridge57 : ((q11EdgeS003G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P02AtanValue.lo)) = N3.frac (-83568384632536103243206570301333) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1338817393841 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-860205861711 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P02LogValue.hi) - (1 : Rat)) = N3.frac (-860205861711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9333291802710757844741 : Int) * (-860205861711 : Int) * (11667161720558920925322244259840000 : Int) = (-8028552317751020057525285054611851 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P02LogValue.hi) - (1 : Rat))) = N3.frac (-8028552317751020057525285054611851) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (1403324585877 : Int) * (9114970094186656972908003328 : Int) = (6207018697772245020273515625 : Int) * 1061122176957626009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082P02AtanValue.hi) = N3.frac (6207018697772245020273515625) (9114970094186656972908003328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8028552317751020057525285054611851 : Int) * 9114970094186656972908003328 + (6207018697772245020273515625 : Int) * 11667161720558920925322244259840000) * (11667161720558920925322244259840000 : Int) = (-83568384602546431575185054611851 : Int) * 11667161720558920925322244259840000 * 9114970094186656972908003328 := rfl
  have hBridge77 : ((q11EdgeS003G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P02AtanValue.hi)) = N3.frac (-83568384602546431575185054611851) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11667161720558920925322244259840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-7875472443 : Int) * 11667161720558920925322244259840000 ≤ (-83568384632536103243206570301333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 355613817165346637448025936494592 rfl
  have hInt80 : (-83568384632536103243206570301333 : Int) * 1099511627776 < ((-7875472443 : Int)+1) * 11667161720558920925322244259840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11311547903393574287874218323345407 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P02AtanValue.lo))) = N3.frac (-7875472443) 1099511627776 := root129_rdn_cert (-7875472443 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11667161720558920925322244259840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-7875472440 : Int)-1) * 11667161720558920925322244259840000 < (-83568384602546431575185054611851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9995283088221630587936614199066623 rfl
  have hInt84 : (-83568384602546431575185054611851 : Int) * 1099511627776 ≤ (-7875472440 : Int) * 11667161720558920925322244259840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1671878632337290337385630060773376 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P02AtanValue.hi))) = N3.frac (-7875472440) 1099511627776 := root129_rup_cert (-7875472440 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082P02.g.lo = N3.frac (-7875472443) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-7875472443 : Int) * 1099511627776 = (-7875472443 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P02AtanValue.lo))) = q11EdgeS003G039082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082P02.g.hi = N3.frac (-984434055) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-7875472440 : Int) * 137438953472 = (-984434055 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P02AtanValue.hi))) = q11EdgeS003G039082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082P02.l.lo = N3.frac (1338817393839) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1338817393839 : Int) * 2199023255552 = (1338817393839 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P02LogValue.lo) = q11EdgeS003G039082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082P02.l.hi = N3.frac (1338817393841) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1338817393841 : Int) * 2199023255552 = (1338817393841 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P02LogValue.hi) = q11EdgeS003G039082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082P02.a.lo = N3.frac (1403324585875) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1403324585875 : Int) * 1099511627776 = (1403324585875 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G039082P02AtanValue.lo = q11EdgeS003G039082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082P02.a.hi = N3.frac (1403324585877) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1403324585877 : Int) * 1099511627776 = (1403324585877 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G039082P02AtanValue.hi = q11EdgeS003G039082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082P02_exact : edge (q11EdgeS003G039082X - pinnedEdge 2) q11EdgeS003G039082Y = q11EdgeS003G039082P02 := by
  rw [q11EdgeS003G039082P02U_exact]
  exact q11EdgeS003G039082P02AtU_exact

end Li2Lean.P0.Q11Data
end
