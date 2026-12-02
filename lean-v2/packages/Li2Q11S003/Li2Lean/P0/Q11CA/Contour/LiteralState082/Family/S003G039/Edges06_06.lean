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
def q11EdgeS003G039082P06U : Rat := ((6680486360316692822241 : Rat) / 5305610884788130045000)
def q11EdgeS003G039082P06LogArgument : Rat := ((52642168214964537603604604609178969624262081 : Rat) / 28149506860782284146139968527831702025000000)
def q11EdgeS003G039082P06AtanArgument : Rat := ((6680486360316692822241 : Rat) / 2830772015650000000000)
theorem q11EdgeS003G039082P06U_exact : q11EdgeS003G039082X - pinnedEdge 6 = q11EdgeS003G039082P06U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 32 - (32 : Int) * 5305610884788130045000) * (5305610884788130045000 : Int) = (6680486360316692822241 : Int) * 5305610884788130045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G039082X - pinnedEdge 6) = N3.frac (6680486360316692822241) (5305610884788130045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082P06U = N3.frac (6680486360316692822241) (5305610884788130045000) := rfl
  have hInt9 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6680486360316692822241 : Int) * 5305610884788130045000 = (6680486360316692822241 : Int) * 5305610884788130045000 := rfl
  have hBridge12 : (q11EdgeS003G039082X - pinnedEdge 6) = q11EdgeS003G039082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082P06LogArgument_exact : q11EdgeS003G039082P06U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082P06LogArgument := by
  have hBridge1 : q11EdgeS003G039082P06U = N3.frac (6680486360316692822241) (5305610884788130045000) := rfl
  have hInt2 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6680486360316692822241 : Int) * (6680486360316692822241 : Int) * (28149506860782284146139968527831702025000000 : Int) = (44628898010377373758682104609178969624262081 : Int) * 5305610884788130045000 * 5305610884788130045000 := rfl
  have hBridge6 : (q11EdgeS003G039082P06U * q11EdgeS003G039082P06U) = N3.frac (44628898010377373758682104609178969624262081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06U ^ 2) = (q11EdgeS003G039082P06U * q11EdgeS003G039082P06U) := pow_two q11EdgeS003G039082P06U
  have hBridge8 : (q11EdgeS003G039082P06U ^ 2) = N3.frac (44628898010377373758682104609178969624262081) (28149506860782284146139968527831702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((44628898010377373758682104609178969624262081 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 28149506860782284146139968527831702025000000) * (28149506860782284146139968527831702025000000 : Int) = (52642168214964537603604604609178969624262081 : Int) * 28149506860782284146139968527831702025000000 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082P06U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (52642168214964537603604604609178969624262081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082P06LogArgument = N3.frac (52642168214964537603604604609178969624262081) (28149506860782284146139968527831702025000000) := rfl
  have hInt23 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52642168214964537603604604609178969624262081 : Int) * 28149506860782284146139968527831702025000000 = (52642168214964537603604604609178969624262081 : Int) * 28149506860782284146139968527831702025000000 := rfl
  have hBridge26 : ((q11EdgeS003G039082P06U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082P06AtanArgument_exact : q11EdgeS003G039082P06U / q11EdgeS003G039082Y = q11EdgeS003G039082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G039082P06U = N3.frac (6680486360316692822241) (5305610884788130045000) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6680486360316692822241 : Int) * 1061122176957626009 * (2830772015650000000000 : Int) = (6680486360316692822241 : Int) * 5305610884788130045000 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082P06U / q11EdgeS003G039082Y) = N3.frac (6680486360316692822241) (2830772015650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082P06AtanArgument = N3.frac (6680486360316692822241) (2830772015650000000000) := rfl
  have hInt10 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6680486360316692822241 : Int) * 2830772015650000000000 = (6680486360316692822241 : Int) * 2830772015650000000000 := rfl
  have hBridge13 : (q11EdgeS003G039082P06U / q11EdgeS003G039082Y) = q11EdgeS003G039082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082P06LogK : Int := 1
def q11EdgeS003G039082P06LogDown : Rat := ((514046980911 : Rat) / 549755813888)
def q11EdgeS003G039082P06LogUp : Rat := ((1028093961823 : Rat) / 1099511627776)
def q11EdgeS003G039082P06LogY : Rat := ((-35708832977 : Rat) / 1063802794799)
theorem q11EdgeS003G039082P06LogK_exact : logRed q11EdgeS003G039082P06LogArgument = q11EdgeS003G039082P06LogK := by
  have hBridge1 : q11EdgeS003G039082P06LogArgument = N3.frac (52642168214964537603604604609178969624262081) (28149506860782284146139968527831702025000000) := rfl
  have hInt2 : (28149506860782284146139968527831702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10565442410377943856389035494063351150087679 : Int) * 52642168214964537603604604609178969624262081 + (19758349564820030480937441484006619928804113 : Int) * 28149506860782284146139968527831702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082P06LogArgument.num = (52642168214964537603604604609178969624262081 : Int) ∧ q11EdgeS003G039082P06LogArgument.den = (28149506860782284146139968527831702025000000 : Nat) := N3.canonical hInt2 (-10565442410377943856389035494063351150087679) (19758349564820030480937441484006619928804113) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 52642168214964537603604604609178969624262081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (52642168214964537603604604609178969624262081 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 52642168214964537603604604609178969624262081 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (52642168214964537603604604609178969624262081 : Int) * 1 * (56299013721564568292279937055663404050000000 : Int) = (52642168214964537603604604609178969624262081 : Int) * 28149506860782284146139968527831702025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082P06LogArgument / pow2z (1 : Int)) = N3.frac (52642168214964537603604604609178969624262081) (56299013721564568292279937055663404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (52642168214964537603604604609178969624262081 : Int) * 3 ≤ (4 : Int) * 56299013721564568292279937055663404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67269550241364660358305934395116707327213757 rfl
  have hBridge42 : (q11EdgeS003G039082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (56299013721564568292279937055663404050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56299013721564568292279937055663404049999999 rfl
  have hInt45 : (2 : Int) * 56299013721564568292279937055663404050000000 ≤ (52642168214964537603604604609178969624262081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45328477201764476226253939716210100772786243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G039082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G039082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 52642168214964537603604604609178969624262081 : Int) - (Nat.log2 28149506860782284146139968527831702025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G039082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G039082P06LogDown_exact : rdn (q11EdgeS003G039082P06LogArgument / pow2z q11EdgeS003G039082P06LogK) = q11EdgeS003G039082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G039082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P06LogArgument = N3.frac (52642168214964537603604604609178969624262081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56299013721564568292279937055663404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52642168214964537603604604609178969624262081 : Int) * 1 * (56299013721564568292279937055663404050000000 : Int) = (52642168214964537603604604609178969624262081 : Int) * 28149506860782284146139968527831702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P06LogArgument / pow2z q11EdgeS003G039082P06LogK) = N3.frac (52642168214964537603604604609178969624262081) (56299013721564568292279937055663404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56299013721564568292279937055663404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1028093961822 : Int) * 56299013721564568292279937055663404050000000 ≤ (52642168214964537603604604609178969624262081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19209610663299714285466390215599604043161856 rfl
  have hInt18 : (52642168214964537603604604609178969624262081 : Int) * 1099511627776 < ((1028093961822 : Int)+1) * 56299013721564568292279937055663404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37089403058264854006813546840063800006838143 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082P06LogArgument / pow2z q11EdgeS003G039082P06LogK)) = N3.frac (1028093961822) 1099511627776 := root129_rdn_cert (1028093961822 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P06LogDown = N3.frac (514046980911) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1028093961822 : Int) * 549755813888 = (514046980911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082P06LogArgument / pow2z q11EdgeS003G039082P06LogK)) = q11EdgeS003G039082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P06LogUp_exact : rup (q11EdgeS003G039082P06LogArgument / pow2z q11EdgeS003G039082P06LogK) = q11EdgeS003G039082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G039082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P06LogArgument = N3.frac (52642168214964537603604604609178969624262081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56299013721564568292279937055663404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52642168214964537603604604609178969624262081 : Int) * 1 * (56299013721564568292279937055663404050000000 : Int) = (52642168214964537603604604609178969624262081 : Int) * 28149506860782284146139968527831702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P06LogArgument / pow2z q11EdgeS003G039082P06LogK) = N3.frac (52642168214964537603604604609178969624262081) (56299013721564568292279937055663404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56299013721564568292279937055663404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1028093961823 : Int)-1) * 56299013721564568292279937055663404050000000 < (52642168214964537603604604609178969624262081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19209610663299714285466390215599604043161855 rfl
  have hInt18 : (52642168214964537603604604609178969624262081 : Int) * 1099511627776 ≤ (1028093961823 : Int) * 56299013721564568292279937055663404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37089403058264854006813546840063800006838144 rfl
  have hBridge19 : (rup (q11EdgeS003G039082P06LogArgument / pow2z q11EdgeS003G039082P06LogK)) = N3.frac (1028093961823) 1099511627776 := root129_rup_cert (1028093961823 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P06LogUp = N3.frac (1028093961823) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1028093961823 : Int) * 1099511627776 = (1028093961823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082P06LogArgument / pow2z q11EdgeS003G039082P06LogK)) = q11EdgeS003G039082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P06LogY_exact : logCoordinate q11EdgeS003G039082P06LogDown = q11EdgeS003G039082P06LogY := by
  have hBridge1 : q11EdgeS003G039082P06LogDown = N3.frac (514046980911) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((514046980911 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-35708832977 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082P06LogDown - (1 : Rat)) = N3.frac (-35708832977) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((514046980911 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1063802794799 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082P06LogDown + (1 : Rat)) = N3.frac (1063802794799) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-35708832977 : Int) * 549755813888 * (1063802794799 : Int) = (-35708832977 : Int) * 549755813888 * (1063802794799 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082P06LogDown - (1 : Rat)) / (q11EdgeS003G039082P06LogDown + (1 : Rat))) = N3.frac (-35708832977) (1063802794799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082P06LogDown = ((q11EdgeS003G039082P06LogDown - (1 : Rat)) / (q11EdgeS003G039082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082P06LogDown = N3.frac (-35708832977) (1063802794799) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hInt23 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-35708832977 : Int) * 1063802794799 = (-35708832977 : Int) * 1063802794799 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082P06LogDown = q11EdgeS003G039082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082P06LogH0 : Rat := ((6433950310615710522130661205929883117254469432662246252315224329814421727238712581158308079038947587638516057779037286605548 : Rat) / 6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465)
def q11EdgeS003G039082P06LogH1 : Rat := ((1895678754408173588431183038978047983528103568144646451355704544382920727683035246680264357334672227 : Rat) / 5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465)
def q11EdgeS003G039082P06LogH2 : Rat := ((1005193549113355796014625272550350497655059641075341645610010502248557615968 : Rat) / 5021922435557769171484549806093417055835761694253981887410662199727700111465)
def q11EdgeS003G039082P06LogH3 : Rat := ((126899668155413694782338781940050205697505409975215 : Rat) / 887519170091068459715088726666429226719692301135093)
def q11EdgeS003G039082P06LogH4 : Rat := ((12459916335217009860097172 : Rat) / 112035962235994166843589699)
def q11EdgeS003G039082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P06LogP1 : Rat := ((1275120752579282682529 : Rat) / 1131676386222163301450401)
def q11EdgeS003G039082P06LogP2 : Rat := ((1625932933658356243869479909893994201835841 : Rat) / 1280691443132854920223793256372913747070263060801)
def q11EdgeS003G039082P06LogP3 : Rat := ((2073260826009884116188605811118350960084023525738270230976721889 : Rat) / 1449328264230236413126854200892761055075255900217599390306107416948831201)
def q11EdgeS003G039082P06LogP4 : Rat := ((2643657904754868686540566421998965526791458298981430243327460964153040415614712177281 : Rat) / 1640170572513714567999769766703462176093913757119491617796437906900347647674916360407125022761601)
def q11EdgeS003G039082P06LogP5 : Rat := ((3370983057073197777998255251437632419659064642196593747705057226573290728130130294206749563885579889423649 : Rat) / 1856142306290257147080971860644404582882161265115341278051019493526253023649995990758676608796398961874132931581748852001)
def q11EdgeS003G039082P06LogP6 : Rat := ((4298410452667186977787035407248094449989699181975091592954829238108183844076752090021117264395826546063299738230114588451728321 : Rat) / 2100552417496629977946469627451544741629211440693646799908467544091928581998397724535300608834139521023262876457456211812220371216853879991102401)
theorem q11EdgeS003G039082P06LogH6_exact : hsum (q11EdgeS003G039082P06LogY ^ 2) 6 0 = q11EdgeS003G039082P06LogH6 := by
  have hBridge1 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hInt2 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35708832977 : Int) * (-35708832977 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1063802794799 * 1063802794799 := rfl
  have hBridge6 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06LogY ^ 2) = (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) := pow_two q11EdgeS003G039082P06LogY
  have hBridge8 : (q11EdgeS003G039082P06LogY ^ 2) = N3.frac (1275120752579282682529) (1131676386222163301450401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082P06LogH5_exact : hsum (q11EdgeS003G039082P06LogY ^ 2) 5 1 = q11EdgeS003G039082P06LogH5 := by
  have hBridge1 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hInt2 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35708832977 : Int) * (-35708832977 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1063802794799 * 1063802794799 := rfl
  have hBridge6 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06LogY ^ 2) = (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) := pow_two q11EdgeS003G039082P06LogY
  have hBridge8 : (q11EdgeS003G039082P06LogY ^ 2) = N3.frac (1275120752579282682529) (1131676386222163301450401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1275120752579282682529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1131676386222163301450401 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH6)) = q11EdgeS003G039082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P06LogY ^ 2) 5 0 q11EdgeS003G039082P06LogH6 q11EdgeS003G039082P06LogH5 q11EdgeS003G039082P06LogH6_exact hBridge32
theorem q11EdgeS003G039082P06LogH4_exact : hsum (q11EdgeS003G039082P06LogY ^ 2) 4 2 = q11EdgeS003G039082P06LogH4 := by
  have hBridge1 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hInt2 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35708832977 : Int) * (-35708832977 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1063802794799 * 1063802794799 := rfl
  have hBridge6 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06LogY ^ 2) = (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) := pow_two q11EdgeS003G039082P06LogY
  have hBridge8 : (q11EdgeS003G039082P06LogY ^ 2) = N3.frac (1275120752579282682529) (1131676386222163301450401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P06LogH4 = N3.frac (12459916335217009860097172) (112035962235994166843589699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12448440248443796315954411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1275120752579282682529 : Int) * (1 : Int) * (12448440248443796315954411 : Int) = (1275120752579282682529 : Int) * 1131676386222163301450401 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH5) = N3.frac (1275120752579282682529) (12448440248443796315954411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12448440248443796315954411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (112035962235994166843589699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12448440248443796315954411 + (1275120752579282682529 : Int) * 9) * (112035962235994166843589699 : Int) = (12459916335217009860097172 : Int) * 9 * 12448440248443796315954411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH5)) = N3.frac (12459916335217009860097172) (112035962235994166843589699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112035962235994166843589699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112035962235994166843589699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12459916335217009860097172 : Int) * 112035962235994166843589699 = (12459916335217009860097172 : Int) * 112035962235994166843589699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH5)) = q11EdgeS003G039082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P06LogY ^ 2) 4 1 q11EdgeS003G039082P06LogH5 q11EdgeS003G039082P06LogH4 q11EdgeS003G039082P06LogH5_exact hBridge32
theorem q11EdgeS003G039082P06LogH3_exact : hsum (q11EdgeS003G039082P06LogY ^ 2) 3 3 = q11EdgeS003G039082P06LogH3 := by
  have hBridge1 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hInt2 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35708832977 : Int) * (-35708832977 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1063802794799 * 1063802794799 := rfl
  have hBridge6 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06LogY ^ 2) = (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) := pow_two q11EdgeS003G039082P06LogY
  have hBridge8 : (q11EdgeS003G039082P06LogY ^ 2) = N3.frac (1275120752579282682529) (1131676386222163301450401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P06LogH3 = N3.frac (126899668155413694782338781940050205697505409975215) (887519170091068459715088726666429226719692301135093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P06LogH4 = N3.frac (12459916335217009860097172) (112035962235994166843589699) := rfl
  have hInt19 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (112035962235994166843589699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126788452870152637102155532380918460959956043019299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1275120752579282682529 : Int) * (12459916335217009860097172 : Int) * (126788452870152637102155532380918460959956043019299 : Int) = (15887897894436811454749937018820676792766707988 : Int) * 1131676386222163301450401 * 112035962235994166843589699 := rfl
  have hBridge23 : ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH4) = N3.frac (15887897894436811454749937018820676792766707988) (126788452870152637102155532380918460959956043019299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126788452870152637102155532380918460959956043019299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (887519170091068459715088726666429226719692301135093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126788452870152637102155532380918460959956043019299 + (15887897894436811454749937018820676792766707988 : Int) * 7) * (887519170091068459715088726666429226719692301135093 : Int) = (126899668155413694782338781940050205697505409975215 : Int) * 7 * 126788452870152637102155532380918460959956043019299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH4)) = N3.frac (126899668155413694782338781940050205697505409975215) (887519170091068459715088726666429226719692301135093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (887519170091068459715088726666429226719692301135093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (887519170091068459715088726666429226719692301135093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126899668155413694782338781940050205697505409975215 : Int) * 887519170091068459715088726666429226719692301135093 = (126899668155413694782338781940050205697505409975215 : Int) * 887519170091068459715088726666429226719692301135093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH4)) = q11EdgeS003G039082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P06LogY ^ 2) 3 2 q11EdgeS003G039082P06LogH4 q11EdgeS003G039082P06LogH3 q11EdgeS003G039082P06LogH4_exact hBridge32
theorem q11EdgeS003G039082P06LogH2_exact : hsum (q11EdgeS003G039082P06LogY ^ 2) 2 4 = q11EdgeS003G039082P06LogH2 := by
  have hBridge1 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hInt2 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35708832977 : Int) * (-35708832977 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1063802794799 * 1063802794799 := rfl
  have hBridge6 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06LogY ^ 2) = (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) := pow_two q11EdgeS003G039082P06LogY
  have hBridge8 : (q11EdgeS003G039082P06LogY ^ 2) = N3.frac (1275120752579282682529) (1131676386222163301450401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P06LogH2 = N3.frac (1005193549113355796014625272550350497655059641075341645610010502248557615968) (5021922435557769171484549806093417055835761694253981887410662199727700111465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P06LogH3 = N3.frac (126899668155413694782338781940050205697505409975215) (887519170091068459715088726666429226719692301135093) := rfl
  have hInt19 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (887519170091068459715088726666429226719692301135093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1004384487111553834296909961218683411167152338850796377482132439945540022293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1275120752579282682529 : Int) * (126899668155413694782338781940050205697505409975215 : Int) * (1004384487111553834296909961218683411167152338850796377482132439945540022293 : Int) = (161812400360392343543062266333417297581460444909053625575612460603518735 : Int) * 1131676386222163301450401 * 887519170091068459715088726666429226719692301135093 := rfl
  have hBridge23 : ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH3) = N3.frac (161812400360392343543062266333417297581460444909053625575612460603518735) (1004384487111553834296909961218683411167152338850796377482132439945540022293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1004384487111553834296909961218683411167152338850796377482132439945540022293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5021922435557769171484549806093417055835761694253981887410662199727700111465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1004384487111553834296909961218683411167152338850796377482132439945540022293 + (161812400360392343543062266333417297581460444909053625575612460603518735 : Int) * 5) * (5021922435557769171484549806093417055835761694253981887410662199727700111465 : Int) = (1005193549113355796014625272550350497655059641075341645610010502248557615968 : Int) * 5 * 1004384487111553834296909961218683411167152338850796377482132439945540022293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH3)) = N3.frac (1005193549113355796014625272550350497655059641075341645610010502248557615968) (5021922435557769171484549806093417055835761694253981887410662199727700111465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5021922435557769171484549806093417055835761694253981887410662199727700111465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5021922435557769171484549806093417055835761694253981887410662199727700111465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1005193549113355796014625272550350497655059641075341645610010502248557615968 : Int) * 5021922435557769171484549806093417055835761694253981887410662199727700111465 = (1005193549113355796014625272550350497655059641075341645610010502248557615968 : Int) * 5021922435557769171484549806093417055835761694253981887410662199727700111465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH3)) = q11EdgeS003G039082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P06LogY ^ 2) 2 3 q11EdgeS003G039082P06LogH3 q11EdgeS003G039082P06LogH2 q11EdgeS003G039082P06LogH3_exact hBridge32
theorem q11EdgeS003G039082P06LogH1_exact : hsum (q11EdgeS003G039082P06LogY ^ 2) 1 5 = q11EdgeS003G039082P06LogH1 := by
  have hBridge1 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hInt2 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35708832977 : Int) * (-35708832977 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1063802794799 * 1063802794799 := rfl
  have hBridge6 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06LogY ^ 2) = (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) := pow_two q11EdgeS003G039082P06LogY
  have hBridge8 : (q11EdgeS003G039082P06LogY ^ 2) = N3.frac (1275120752579282682529) (1131676386222163301450401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P06LogH1 = N3.frac (1895678754408173588431183038978047983528103568144646451355704544382920727683035246680264357334672227) (5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P06LogH2 = N3.frac (1005193549113355796014625272550350497655059641075341645610010502248557615968) (5021922435557769171484549806093417055835761694253981887410662199727700111465) := rfl
  have hInt19 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5021922435557769171484549806093417055835761694253981887410662199727700111465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1275120752579282682529 : Int) * (1005193549113355796014625272550350497655059641075341645610010502248557615968 : Int) * (5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465 : Int) = (1281743154833262391448958435549170139633178671633632800818761913019194618506850410034956045023072 : Int) * 1131676386222163301450401 * 5021922435557769171484549806093417055835761694253981887410662199727700111465 := rfl
  have hBridge23 : ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH2) = N3.frac (1281743154833262391448958435549170139633178671633632800818761913019194618506850410034956045023072) (5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465 + (1281743154833262391448958435549170139633178671633632800818761913019194618506850410034956045023072 : Int) * 3) * (5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465 : Int) = (1895678754408173588431183038978047983528103568144646451355704544382920727683035246680264357334672227 : Int) * 3 * 5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH2)) = N3.frac (1895678754408173588431183038978047983528103568144646451355704544382920727683035246680264357334672227) (5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1895678754408173588431183038978047983528103568144646451355704544382920727683035246680264357334672227 : Int) * 5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465 = (1895678754408173588431183038978047983528103568144646451355704544382920727683035246680264357334672227 : Int) * 5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH2)) = q11EdgeS003G039082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P06LogY ^ 2) 1 4 q11EdgeS003G039082P06LogH2 q11EdgeS003G039082P06LogH1 q11EdgeS003G039082P06LogH2_exact hBridge32
theorem q11EdgeS003G039082P06LogH0_exact : hsum (q11EdgeS003G039082P06LogY ^ 2) 0 6 = q11EdgeS003G039082P06LogH0 := by
  have hBridge1 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hInt2 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35708832977 : Int) * (-35708832977 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1063802794799 * 1063802794799 := rfl
  have hBridge6 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06LogY ^ 2) = (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) := pow_two q11EdgeS003G039082P06LogY
  have hBridge8 : (q11EdgeS003G039082P06LogY ^ 2) = N3.frac (1275120752579282682529) (1131676386222163301450401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P06LogH0 = N3.frac (6433950310615710522130661205929883117254469432662246252315224329814421727238712581158308079038947587638516057779037286605548) (6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P06LogH1 = N3.frac (1895678754408173588431183038978047983528103568144646451355704544382920727683035246680264357334672227) (5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465) := rfl
  have hInt19 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1275120752579282682529 : Int) * (1895678754408173588431183038978047983528103568144646451355704544382920727683035246680264357334672227 : Int) * (6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465 : Int) = (2417219319969507495093708797021237567780649037588723868441784745955000291476473179493629559425184744645449848277514422083 : Int) * 1131676386222163301450401 * 5683191033760020978119202241627496440165411168419038455664657347409704599193585188810688203868947465 := rfl
  have hBridge23 : ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH1) = N3.frac (2417219319969507495093708797021237567780649037588723868441784745955000291476473179493629559425184744645449848277514422083) (6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465 + (2417219319969507495093708797021237567780649037588723868441784745955000291476473179493629559425184744645449848277514422083 : Int) * 1) * (6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465 : Int) = (6433950310615710522130661205929883117254469432662246252315224329814421727238712581158308079038947587638516057779037286605548 : Int) * 1 * 6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH1)) = N3.frac (6433950310615710522130661205929883117254469432662246252315224329814421727238712581158308079038947587638516057779037286605548) (6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6433950310615710522130661205929883117254469432662246252315224329814421727238712581158308079038947587638516057779037286605548 : Int) * 6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465 = (6433950310615710522130661205929883117254469432662246252315224329814421727238712581158308079038947587638516057779037286605548 : Int) * 6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P06LogY ^ 2) * q11EdgeS003G039082P06LogH1)) = q11EdgeS003G039082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P06LogY ^ 2) 0 5 q11EdgeS003G039082P06LogH1 q11EdgeS003G039082P06LogH0 q11EdgeS003G039082P06LogH1_exact hBridge32
theorem q11EdgeS003G039082P06LogP0_exact : (q11EdgeS003G039082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P06LogP0 := by
  have hBridge1 : q11EdgeS003G039082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082P06LogP1_exact : (q11EdgeS003G039082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P06LogP1 := by
  have hBridge1 : q11EdgeS003G039082P06LogP1 = N3.frac (1275120752579282682529) (1131676386222163301450401) := rfl
  have hBridge2 : q11EdgeS003G039082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hInt4 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35708832977 : Int) * (-35708832977 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1063802794799 * 1063802794799 := rfl
  have hBridge8 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P06LogY ^ 2) = (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) := pow_two q11EdgeS003G039082P06LogY
  have hBridge10 : (q11EdgeS003G039082P06LogY ^ 2) = N3.frac (1275120752579282682529) (1131676386222163301450401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1275120752579282682529 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1 * 1131676386222163301450401 := rfl
  have hBridge15 : (q11EdgeS003G039082P06LogP0 * (q11EdgeS003G039082P06LogY ^ 2)) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1275120752579282682529 : Int) * 1131676386222163301450401 = (1275120752579282682529 : Int) * 1131676386222163301450401 := rfl
  have hBridge19 : (q11EdgeS003G039082P06LogP0 * (q11EdgeS003G039082P06LogY ^ 2)) = q11EdgeS003G039082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P06LogY ^ 2) 0 q11EdgeS003G039082P06LogP0 q11EdgeS003G039082P06LogP1 q11EdgeS003G039082P06LogP0_exact hBridge19
theorem q11EdgeS003G039082P06LogP2_exact : (q11EdgeS003G039082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P06LogP2 := by
  have hBridge1 : q11EdgeS003G039082P06LogP2 = N3.frac (1625932933658356243869479909893994201835841) (1280691443132854920223793256372913747070263060801) := rfl
  have hBridge2 : q11EdgeS003G039082P06LogP1 = N3.frac (1275120752579282682529) (1131676386222163301450401) := rfl
  have hBridge3 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hInt4 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35708832977 : Int) * (-35708832977 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1063802794799 * 1063802794799 := rfl
  have hBridge8 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P06LogY ^ 2) = (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) := pow_two q11EdgeS003G039082P06LogY
  have hBridge10 : (q11EdgeS003G039082P06LogY ^ 2) = N3.frac (1275120752579282682529) (1131676386222163301450401) := hBridge9.trans hBridge8
  have hInt11 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1280691443132854920223793256372913747070263060801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1275120752579282682529 : Int) * (1275120752579282682529 : Int) * (1280691443132854920223793256372913747070263060801 : Int) = (1625932933658356243869479909893994201835841 : Int) * 1131676386222163301450401 * 1131676386222163301450401 := rfl
  have hBridge15 : (q11EdgeS003G039082P06LogP1 * (q11EdgeS003G039082P06LogY ^ 2)) = N3.frac (1625932933658356243869479909893994201835841) (1280691443132854920223793256372913747070263060801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1280691443132854920223793256372913747070263060801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1280691443132854920223793256372913747070263060801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1625932933658356243869479909893994201835841 : Int) * 1280691443132854920223793256372913747070263060801 = (1625932933658356243869479909893994201835841 : Int) * 1280691443132854920223793256372913747070263060801 := rfl
  have hBridge19 : (q11EdgeS003G039082P06LogP1 * (q11EdgeS003G039082P06LogY ^ 2)) = q11EdgeS003G039082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P06LogY ^ 2) 1 q11EdgeS003G039082P06LogP1 q11EdgeS003G039082P06LogP2 q11EdgeS003G039082P06LogP1_exact hBridge19
theorem q11EdgeS003G039082P06LogP3_exact : (q11EdgeS003G039082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P06LogP3 := by
  have hBridge1 : q11EdgeS003G039082P06LogP3 = N3.frac (2073260826009884116188605811118350960084023525738270230976721889) (1449328264230236413126854200892761055075255900217599390306107416948831201) := rfl
  have hBridge2 : q11EdgeS003G039082P06LogP2 = N3.frac (1625932933658356243869479909893994201835841) (1280691443132854920223793256372913747070263060801) := rfl
  have hBridge3 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hInt4 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35708832977 : Int) * (-35708832977 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1063802794799 * 1063802794799 := rfl
  have hBridge8 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P06LogY ^ 2) = (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) := pow_two q11EdgeS003G039082P06LogY
  have hBridge10 : (q11EdgeS003G039082P06LogY ^ 2) = N3.frac (1275120752579282682529) (1131676386222163301450401) := hBridge9.trans hBridge8
  have hInt11 : (1280691443132854920223793256372913747070263060801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1449328264230236413126854200892761055075255900217599390306107416948831201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1625932933658356243869479909893994201835841 : Int) * (1275120752579282682529 : Int) * (1449328264230236413126854200892761055075255900217599390306107416948831201 : Int) = (2073260826009884116188605811118350960084023525738270230976721889 : Int) * 1280691443132854920223793256372913747070263060801 * 1131676386222163301450401 := rfl
  have hBridge15 : (q11EdgeS003G039082P06LogP2 * (q11EdgeS003G039082P06LogY ^ 2)) = N3.frac (2073260826009884116188605811118350960084023525738270230976721889) (1449328264230236413126854200892761055075255900217599390306107416948831201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1449328264230236413126854200892761055075255900217599390306107416948831201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1449328264230236413126854200892761055075255900217599390306107416948831201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2073260826009884116188605811118350960084023525738270230976721889 : Int) * 1449328264230236413126854200892761055075255900217599390306107416948831201 = (2073260826009884116188605811118350960084023525738270230976721889 : Int) * 1449328264230236413126854200892761055075255900217599390306107416948831201 := rfl
  have hBridge19 : (q11EdgeS003G039082P06LogP2 * (q11EdgeS003G039082P06LogY ^ 2)) = q11EdgeS003G039082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P06LogY ^ 2) 2 q11EdgeS003G039082P06LogP2 q11EdgeS003G039082P06LogP3 q11EdgeS003G039082P06LogP2_exact hBridge19
theorem q11EdgeS003G039082P06LogP4_exact : (q11EdgeS003G039082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P06LogP4 := by
  have hBridge1 : q11EdgeS003G039082P06LogP4 = N3.frac (2643657904754868686540566421998965526791458298981430243327460964153040415614712177281) (1640170572513714567999769766703462176093913757119491617796437906900347647674916360407125022761601) := rfl
  have hBridge2 : q11EdgeS003G039082P06LogP3 = N3.frac (2073260826009884116188605811118350960084023525738270230976721889) (1449328264230236413126854200892761055075255900217599390306107416948831201) := rfl
  have hBridge3 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hInt4 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35708832977 : Int) * (-35708832977 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1063802794799 * 1063802794799 := rfl
  have hBridge8 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P06LogY ^ 2) = (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) := pow_two q11EdgeS003G039082P06LogY
  have hBridge10 : (q11EdgeS003G039082P06LogY ^ 2) = N3.frac (1275120752579282682529) (1131676386222163301450401) := hBridge9.trans hBridge8
  have hInt11 : (1449328264230236413126854200892761055075255900217599390306107416948831201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1640170572513714567999769766703462176093913757119491617796437906900347647674916360407125022761601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2073260826009884116188605811118350960084023525738270230976721889 : Int) * (1275120752579282682529 : Int) * (1640170572513714567999769766703462176093913757119491617796437906900347647674916360407125022761601 : Int) = (2643657904754868686540566421998965526791458298981430243327460964153040415614712177281 : Int) * 1449328264230236413126854200892761055075255900217599390306107416948831201 * 1131676386222163301450401 := rfl
  have hBridge15 : (q11EdgeS003G039082P06LogP3 * (q11EdgeS003G039082P06LogY ^ 2)) = N3.frac (2643657904754868686540566421998965526791458298981430243327460964153040415614712177281) (1640170572513714567999769766703462176093913757119491617796437906900347647674916360407125022761601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1640170572513714567999769766703462176093913757119491617796437906900347647674916360407125022761601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1640170572513714567999769766703462176093913757119491617796437906900347647674916360407125022761601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2643657904754868686540566421998965526791458298981430243327460964153040415614712177281 : Int) * 1640170572513714567999769766703462176093913757119491617796437906900347647674916360407125022761601 = (2643657904754868686540566421998965526791458298981430243327460964153040415614712177281 : Int) * 1640170572513714567999769766703462176093913757119491617796437906900347647674916360407125022761601 := rfl
  have hBridge19 : (q11EdgeS003G039082P06LogP3 * (q11EdgeS003G039082P06LogY ^ 2)) = q11EdgeS003G039082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P06LogY ^ 2) 3 q11EdgeS003G039082P06LogP3 q11EdgeS003G039082P06LogP4 q11EdgeS003G039082P06LogP3_exact hBridge19
theorem q11EdgeS003G039082P06LogP5_exact : (q11EdgeS003G039082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P06LogP5 := by
  have hBridge1 : q11EdgeS003G039082P06LogP5 = N3.frac (3370983057073197777998255251437632419659064642196593747705057226573290728130130294206749563885579889423649) (1856142306290257147080971860644404582882161265115341278051019493526253023649995990758676608796398961874132931581748852001) := rfl
  have hBridge2 : q11EdgeS003G039082P06LogP4 = N3.frac (2643657904754868686540566421998965526791458298981430243327460964153040415614712177281) (1640170572513714567999769766703462176093913757119491617796437906900347647674916360407125022761601) := rfl
  have hBridge3 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hInt4 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35708832977 : Int) * (-35708832977 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1063802794799 * 1063802794799 := rfl
  have hBridge8 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P06LogY ^ 2) = (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) := pow_two q11EdgeS003G039082P06LogY
  have hBridge10 : (q11EdgeS003G039082P06LogY ^ 2) = N3.frac (1275120752579282682529) (1131676386222163301450401) := hBridge9.trans hBridge8
  have hInt11 : (1640170572513714567999769766703462176093913757119491617796437906900347647674916360407125022761601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1856142306290257147080971860644404582882161265115341278051019493526253023649995990758676608796398961874132931581748852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2643657904754868686540566421998965526791458298981430243327460964153040415614712177281 : Int) * (1275120752579282682529 : Int) * (1856142306290257147080971860644404582882161265115341278051019493526253023649995990758676608796398961874132931581748852001 : Int) = (3370983057073197777998255251437632419659064642196593747705057226573290728130130294206749563885579889423649 : Int) * 1640170572513714567999769766703462176093913757119491617796437906900347647674916360407125022761601 * 1131676386222163301450401 := rfl
  have hBridge15 : (q11EdgeS003G039082P06LogP4 * (q11EdgeS003G039082P06LogY ^ 2)) = N3.frac (3370983057073197777998255251437632419659064642196593747705057226573290728130130294206749563885579889423649) (1856142306290257147080971860644404582882161265115341278051019493526253023649995990758676608796398961874132931581748852001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1856142306290257147080971860644404582882161265115341278051019493526253023649995990758676608796398961874132931581748852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1856142306290257147080971860644404582882161265115341278051019493526253023649995990758676608796398961874132931581748852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3370983057073197777998255251437632419659064642196593747705057226573290728130130294206749563885579889423649 : Int) * 1856142306290257147080971860644404582882161265115341278051019493526253023649995990758676608796398961874132931581748852001 = (3370983057073197777998255251437632419659064642196593747705057226573290728130130294206749563885579889423649 : Int) * 1856142306290257147080971860644404582882161265115341278051019493526253023649995990758676608796398961874132931581748852001 := rfl
  have hBridge19 : (q11EdgeS003G039082P06LogP4 * (q11EdgeS003G039082P06LogY ^ 2)) = q11EdgeS003G039082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P06LogY ^ 2) 4 q11EdgeS003G039082P06LogP4 q11EdgeS003G039082P06LogP5 q11EdgeS003G039082P06LogP4_exact hBridge19
theorem q11EdgeS003G039082P06LogP6_exact : (q11EdgeS003G039082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P06LogP6 := by
  have hBridge1 : q11EdgeS003G039082P06LogP6 = N3.frac (4298410452667186977787035407248094449989699181975091592954829238108183844076752090021117264395826546063299738230114588451728321) (2100552417496629977946469627451544741629211440693646799908467544091928581998397724535300608834139521023262876457456211812220371216853879991102401) := rfl
  have hBridge2 : q11EdgeS003G039082P06LogP5 = N3.frac (3370983057073197777998255251437632419659064642196593747705057226573290728130130294206749563885579889423649) (1856142306290257147080971860644404582882161265115341278051019493526253023649995990758676608796398961874132931581748852001) := rfl
  have hBridge3 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hInt4 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35708832977 : Int) * (-35708832977 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1063802794799 * 1063802794799 := rfl
  have hBridge8 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P06LogY ^ 2) = (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) := pow_two q11EdgeS003G039082P06LogY
  have hBridge10 : (q11EdgeS003G039082P06LogY ^ 2) = N3.frac (1275120752579282682529) (1131676386222163301450401) := hBridge9.trans hBridge8
  have hInt11 : (1856142306290257147080971860644404582882161265115341278051019493526253023649995990758676608796398961874132931581748852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2100552417496629977946469627451544741629211440693646799908467544091928581998397724535300608834139521023262876457456211812220371216853879991102401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3370983057073197777998255251437632419659064642196593747705057226573290728130130294206749563885579889423649 : Int) * (1275120752579282682529 : Int) * (2100552417496629977946469627451544741629211440693646799908467544091928581998397724535300608834139521023262876457456211812220371216853879991102401 : Int) = (4298410452667186977787035407248094449989699181975091592954829238108183844076752090021117264395826546063299738230114588451728321 : Int) * 1856142306290257147080971860644404582882161265115341278051019493526253023649995990758676608796398961874132931581748852001 * 1131676386222163301450401 := rfl
  have hBridge15 : (q11EdgeS003G039082P06LogP5 * (q11EdgeS003G039082P06LogY ^ 2)) = N3.frac (4298410452667186977787035407248094449989699181975091592954829238108183844076752090021117264395826546063299738230114588451728321) (2100552417496629977946469627451544741629211440693646799908467544091928581998397724535300608834139521023262876457456211812220371216853879991102401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2100552417496629977946469627451544741629211440693646799908467544091928581998397724535300608834139521023262876457456211812220371216853879991102401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2100552417496629977946469627451544741629211440693646799908467544091928581998397724535300608834139521023262876457456211812220371216853879991102401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4298410452667186977787035407248094449989699181975091592954829238108183844076752090021117264395826546063299738230114588451728321 : Int) * 2100552417496629977946469627451544741629211440693646799908467544091928581998397724535300608834139521023262876457456211812220371216853879991102401 = (4298410452667186977787035407248094449989699181975091592954829238108183844076752090021117264395826546063299738230114588451728321 : Int) * 2100552417496629977946469627451544741629211440693646799908467544091928581998397724535300608834139521023262876457456211812220371216853879991102401 := rfl
  have hBridge19 : (q11EdgeS003G039082P06LogP5 * (q11EdgeS003G039082P06LogY ^ 2)) = q11EdgeS003G039082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P06LogY ^ 2) 5 q11EdgeS003G039082P06LogP5 q11EdgeS003G039082P06LogP6 q11EdgeS003G039082P06LogP5_exact hBridge19
def q11EdgeS003G039082P06LogPositive : QI := ⟨((688280688471 : Rat) / 1099511627776), ((688280688473 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082P06LogPositive_exact : logPos q11EdgeS003G039082P06LogArgument q11EdgeS003G039082P06LogK = q11EdgeS003G039082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082P06LogArgument q11EdgeS003G039082P06LogK q11EdgeS003G039082P06LogDown q11EdgeS003G039082P06LogUp q11EdgeS003G039082P06LogY q11EdgeS003G039082P06LogH0 q11EdgeS003G039082P06LogP6 q11EdgeS003G039082P06LogPositive
    q11EdgeS003G039082P06LogDown_exact q11EdgeS003G039082P06LogUp_exact q11EdgeS003G039082P06LogY_exact q11EdgeS003G039082P06LogH0_exact q11EdgeS003G039082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P06LogDown = N3.frac (514046980911) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G039082P06LogUp = N3.frac (1028093961823) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082P06LogY = N3.frac (-35708832977) (1063802794799) := rfl
  have hBridge7 : q11EdgeS003G039082P06LogH0 = N3.frac (6433950310615710522130661205929883117254469432662246252315224329814421727238712581158308079038947587638516057779037286605548) (6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465) := rfl
  have hBridge8 : q11EdgeS003G039082P06LogP6 = N3.frac (4298410452667186977787035407248094449989699181975091592954829238108183844076752090021117264395826546063299738230114588451728321) (2100552417496629977946469627451544741629211440693646799908467544091928581998397724535300608834139521023262876457456211812220371216853879991102401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (514046980911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514046980910 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1063802794799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1063802794798 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-35708832977 : Int) * 1 < (0 : Int) * 1063802794799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35708832976 rfl
  have hBridge16 : q11EdgeS003G039082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G039082P06LogY) = N3.frac (35708832977) (1063802794799) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-35708832977) (1063802794799))
  have hInt18 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6841882877362661311615008665919343887035948014498036464170923116983245078932209777076390154438960523118231638103423419928250605575798535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-35708832977 : Int) * (6433950310615710522130661205929883117254469432662246252315224329814421727238712581158308079038947587638516057779037286605548 : Int) * (6841882877362661311615008665919343887035948014498036464170923116983245078932209777076390154438960523118231638103423419928250605575798535 : Int) = (-229748857024093677066945243173123598207171955777688099877568545147629946863807038969090580390311494084840839759364124039252792813556396 : Int) * 1063802794799 * 6431533091295741014635567497132861879686688783624657528446782545068466726947236107978814449479522402893870607930759772183465 := rfl
  have hBridge22 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogH0) = N3.frac (-229748857024093677066945243173123598207171955777688099877568545147629946863807038969090580390311494084840839759364124039252792813556396) (6841882877362661311615008665919343887035948014498036464170923116983245078932209777076390154438960523118231638103423419928250605575798535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6841882877362661311615008665919343887035948014498036464170923116983245078932209777076390154438960523118231638103423419928250605575798535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6841882877362661311615008665919343887035948014498036464170923116983245078932209777076390154438960523118231638103423419928250605575798535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-229748857024093677066945243173123598207171955777688099877568545147629946863807038969090580390311494084840839759364124039252792813556396 : Int) * (6841882877362661311615008665919343887035948014498036464170923116983245078932209777076390154438960523118231638103423419928250605575798535 : Int) = (-459497714048187354133890486346247196414343911555376199755137090295259893727614077938181160780622988169681679518728248078505585627112792 : Int) * 1 * 6841882877362661311615008665919343887035948014498036464170923116983245078932209777076390154438960523118231638103423419928250605575798535 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogH0)) = N3.frac (-459497714048187354133890486346247196414343911555376199755137090295259893727614077938181160780622988169681679518728248078505585627112792) (6841882877362661311615008665919343887035948014498036464170923116983245078932209777076390154438960523118231638103423419928250605575798535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2100552417496629977946469627451544741629211440693646799908467544091928581998397724535300608834139521023262876457456211812220371216853879991102401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2234573532354710837703420124498321628094947491188406704906010510790177386107804539900614921211363891508846264269505778548003347482170414026541679436799212399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35708832977 : Int) * (4298410452667186977787035407248094449989699181975091592954829238108183844076752090021117264395826546063299738230114588451728321 : Int) * (2234573532354710837703420124498321628094947491188406704906010510790177386107804539900614921211363891508846264269505778548003347482170414026541679436799212399 : Int) = (153491220920883543958226656433407379916202847459622074667100867169161300344946551151199744797241718949237167221946983430593859641569641617 : Int) * 1063802794799 * 2100552417496629977946469627451544741629211440693646799908467544091928581998397724535300608834139521023262876457456211812220371216853879991102401 := rfl
  have hBridge32 : ((-q11EdgeS003G039082P06LogY) * q11EdgeS003G039082P06LogP6) = N3.frac (153491220920883543958226656433407379916202847459622074667100867169161300344946551151199744797241718949237167221946983430593859641569641617) (2234573532354710837703420124498321628094947491188406704906010510790177386107804539900614921211363891508846264269505778548003347482170414026541679436799212399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1063802794799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-35708832977 : Int) * (-35708832977 : Int) * (1131676386222163301450401 : Int) = (1275120752579282682529 : Int) * 1063802794799 * 1063802794799 := rfl
  have hBridge37 : (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) = N3.frac (1275120752579282682529) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G039082P06LogY ^ 2) = (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogY) := pow_two q11EdgeS003G039082P06LogY
  have hBridge39 : (q11EdgeS003G039082P06LogY ^ 2) = N3.frac (1275120752579282682529) (1131676386222163301450401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1131676386222163301450401 - (1275120752579282682529 : Int) * 1) * (1131676386222163301450401 : Int) = (1130401265469584018767872 : Int) * 1 * 1131676386222163301450401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G039082P06LogY ^ 2)) = N3.frac (1130401265469584018767872) (1131676386222163301450401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2234573532354710837703420124498321628094947491188406704906010510790177386107804539900614921211363891508846264269505778548003347482170414026541679436799212399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1131676386222163301450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2232055717969821376019398274063127279363670371364420134899889280634959478466933945102566237864241185632958230053023558788078189690868645521936249243438153728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1130401265469584018767872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (153491220920883543958226656433407379916202847459622074667100867169161300344946551151199744797241718949237167221946983430593859641569641617 : Int) * 1131676386222163301450401 * (2232055717969821376019398274063127279363670371364420134899889280634959478466933945102566237864241185632958230053023558788078189690868645521936249243438153728 : Int) = (153491220920883543958226656433407379916202847459622074667100867169161300344946551151199744797241718949237167221946983430593859641569641617 : Int) * 2234573532354710837703420124498321628094947491188406704906010510790177386107804539900614921211363891508846264269505778548003347482170414026541679436799212399 * (1130401265469584018767872 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G039082P06LogY) * q11EdgeS003G039082P06LogP6) / ((1 : Rat) - (q11EdgeS003G039082P06LogY ^ 2))) = N3.frac (153491220920883543958226656433407379916202847459622074667100867169161300344946551151199744797241718949237167221946983430593859641569641617) (2232055717969821376019398274063127279363670371364420134899889280634959478466933945102566237864241185632958230053023558788078189690868645521936249243438153728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2232055717969821376019398274063127279363670371364420134899889280634959478466933945102566237864241185632958230053023558788078189690868645521936249243438153728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1116027858984910688009699137031563639681835185682210067449944640317479739233466972551283118932120592816479115026511779394039094845434322760968124621719076864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (153491220920883543958226656433407379916202847459622074667100867169161300344946551151199744797241718949237167221946983430593859641569641617 : Int) * (1116027858984910688009699137031563639681835185682210067449944640317479739233466972551283118932120592816479115026511779394039094845434322760968124621719076864 : Int) = (153491220920883543958226656433407379916202847459622074667100867169161300344946551151199744797241718949237167221946983430593859641569641617 : Int) * 1 * 2232055717969821376019398274063127279363670371364420134899889280634959478466933945102566237864241185632958230053023558788078189690868645521936249243438153728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G039082P06LogY) * q11EdgeS003G039082P06LogP6) / ((1 : Rat) - (q11EdgeS003G039082P06LogY ^ 2)))) = N3.frac (153491220920883543958226656433407379916202847459622074667100867169161300344946551151199744797241718949237167221946983430593859641569641617) (1116027858984910688009699137031563639681835185682210067449944640317479739233466972551283118932120592816479115026511779394039094845434322760968124621719076864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G039082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G039082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G039082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G039082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1028093961823 : Int) * 549755813888 - (514046980911 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G039082P06LogUp - q11EdgeS003G039082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1028093961822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (514046980911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1028093961822 : Int) = (1 : Int) * 1099511627776 * (514046980911 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G039082P06LogUp - q11EdgeS003G039082P06LogDown) / q11EdgeS003G039082P06LogDown) = N3.frac (1) (1028093961822) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6841882877362661311615008665919343887035948014498036464170923116983245078932209777076390154438960523118231638103423419928250605575798535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1116027858984910688009699137031563639681835185682210067449944640317479739233466972551283118932120592816479115026511779394039094845434322760968124621719076864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-459497714048187354133890486346247196414343911555376199755137090295259893727614077938181160780622988169681679518728248078505585627112792 : Int) * 1116027858984910688009699137031563639681835185682210067449944640317479739233466972551283118932120592816479115026511779394039094845434322760968124621719076864 - (153491220920883543958226656433407379916202847459622074667100867169161300344946551151199744797241718949237167221946983430593859641569641617 : Int) * 6841882877362661311615008665919343887035948014498036464170923116983245078932209777076390154438960523118231638103423419928250605575798535) * (1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920 : Int) = (-86569466240075340051840873028596157167322034015984475100078443908299951512753850610914034787341825856453073373167373193102104958126173865209707161549704370739 : Int) * 6841882877362661311615008665919343887035948014498036464170923116983245078932209777076390154438960523118231638103423419928250605575798535 * 1116027858984910688009699137031563639681835185682210067449944640317479739233466972551283118932120592816479115026511779394039094845434322760968124621719076864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P06LogY) * q11EdgeS003G039082P06LogP6) / ((1 : Rat) - (q11EdgeS003G039082P06LogY ^ 2))))) = N3.frac (-86569466240075340051840873028596157167322034015984475100078443908299951512753850610914034787341825856453073373167373193102104958126173865209707161549704370739) (1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G039082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (122929780686146912064666986777444458373310054727835905828922849613827619439568934755013656841907433004668557916223631401072993712089218405620401758011392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-86569466240075340051840873028596157167322034015984475100078443908299951512753850610914034787341825856453073373167373193102104958126173865209707161549704370739 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920) * (122929780686146912064666986777444458373310054727835905828922849613827619439568934755013656841907433004668557916223631401072993712089218405620401758011392000000000000000000000 : Int) = (76952523235639372508956647163206995822784283941505470349450712204567463233535897963853070798822825394207292811624693178814457492353656571994200262018180111897470288037206589 : Int) * 1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P06LogY) * q11EdgeS003G039082P06LogP6) / ((1 : Rat) - (q11EdgeS003G039082P06LogY ^ 2))))) + ((q11EdgeS003G039082P06LogK : Rat) * L2.lo)) = N3.frac (76952523235639372508956647163206995822784283941505470349450712204567463233535897963853070798822825394207292811624693178814457492353656571994200262018180111897470288037206589) (122929780686146912064666986777444458373310054727835905828922849613827619439568934755013656841907433004668557916223631401072993712089218405620401758011392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6841882877362661311615008665919343887035948014498036464170923116983245078932209777076390154438960523118231638103423419928250605575798535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1116027858984910688009699137031563639681835185682210067449944640317479739233466972551283118932120592816479115026511779394039094845434322760968124621719076864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-459497714048187354133890486346247196414343911555376199755137090295259893727614077938181160780622988169681679518728248078505585627112792 : Int) * 1116027858984910688009699137031563639681835185682210067449944640317479739233466972551283118932120592816479115026511779394039094845434322760968124621719076864 + (153491220920883543958226656433407379916202847459622074667100867169161300344946551151199744797241718949237167221946983430593859641569641617 : Int) * 6841882877362661311615008665919343887035948014498036464170923116983245078932209777076390154438960523118231638103423419928250605575798535) * (1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920 : Int) = (-86569466240075339697276152701355170623818457654813427493649866276572959031750847450151430990515292697181662891539002420364248675428642140537891389523832235469 : Int) * 6841882877362661311615008665919343887035948014498036464170923116983245078932209777076390154438960523118231638103423419928250605575798535 * 1116027858984910688009699137031563639681835185682210067449944640317479739233466972551283118932120592816479115026511779394039094845434322760968124621719076864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P06LogY) * q11EdgeS003G039082P06LogP6) / ((1 : Rat) - (q11EdgeS003G039082P06LogY ^ 2))))) = N3.frac (-86569466240075339697276152701355170623818457654813427493649866276572959031750847450151430990515292697181662891539002420364248675428642140537891389523832235469) (1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1028093961822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-86569466240075339697276152701355170623818457654813427493649866276572959031750847450151430990515292697181662891539002420364248675428642140537891389523832235469 : Int) * 1028093961822 + (1 : Int) * 1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920) * (1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920 : Int) = (-86569466238821551400685858981252304398202236992686625782775191056526896501977048205608848394523632059014122638737813862411962337114730203793774058029017884109 : Int) * 1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920 * 1028093961822 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P06LogY) * q11EdgeS003G039082P06LogP6) / ((1 : Rat) - (q11EdgeS003G039082P06LogY ^ 2))))) + ((q11EdgeS003G039082P06LogUp - q11EdgeS003G039082P06LogDown) / q11EdgeS003G039082P06LogDown)) = N3.frac (-86569466238821551400685858981252304398202236992686625782775191056526896501977048205608848394523632059014122638737813862411962337114730203793774058029017884109) (1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G039082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (122929780686146912064666986777444458373310054727835905828922849613827619439568934755013656841907433004668557916223631401072993712089218405620401758011392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-86569466238821551400685858981252304398202236992686625782775191056526896501977048205608848394523632059014122638737813862411962337114730203793774058029017884109 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920) * (122929780686146912064666986777444458373310054727835905828922849613827619439568934755013656841907433004668557916223631401072993712089218405620401758011392000000000000000000000 : Int) = (76952523235758943112560394171003419221161797781853647813090522050609715548931395139534363856420257354383348980829038749893060855282720823571200713875476400332349417822561731 : Int) * 1289012177127571844651202503271456003832519639462952627904686059566689098814654353296732002366599284703033377855621105200115154546476642788918183938085533777920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P06LogY) * q11EdgeS003G039082P06LogP6) / ((1 : Rat) - (q11EdgeS003G039082P06LogY ^ 2))))) + ((q11EdgeS003G039082P06LogUp - q11EdgeS003G039082P06LogDown) / q11EdgeS003G039082P06LogDown)) + ((q11EdgeS003G039082P06LogK : Rat) * L2.hi)) = N3.frac (76952523235758943112560394171003419221161797781853647813090522050609715548931395139534363856420257354383348980829038749893060855282720823571200713875476400332349417822561731) (122929780686146912064666986777444458373310054727835905828922849613827619439568934755013656841907433004668557916223631401072993712089218405620401758011392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (122929780686146912064666986777444458373310054727835905828922849613827619439568934755013656841907433004668557916223631401072993712089218405620401758011392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (688280688471 : Int) * 122929780686146912064666986777444458373310054727835905828922849613827619439568934755013656841907433004668557916223631401072993712089218405620401758011392000000000000000000000 ≤ (76952523235639372508956647163206995822784283941505470349450712204567463233535897963853070798822825394207292811624693178814457492353656571994200262018180111897470288037206589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38073475318458529308491250394835265813671080088115246978010612530598009721054432754469780502706200734591971104593555018306810942328206635235296116475748416384596723382616064 rfl
  have hInt115 : (76952523235639372508956647163206995822784283941505470349450712204567463233535897963853070798822825394207292811624693178814457492353656571994200262018180111897470288037206589 : Int) * 1099511627776 < ((688280688471 : Int)+1) * 122929780686146912064666986777444458373310054727835905828922849613827619439568934755013656841907433004668557916223631401072993712089218405620401758011392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84856305367688382756175736382609192559638974639720658850912237083229609718514502000543876339201232270076586811630076382766182769761011770385105641535643583615403276617383935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P06LogY) * q11EdgeS003G039082P06LogP6) / ((1 : Rat) - (q11EdgeS003G039082P06LogY ^ 2))))) + ((q11EdgeS003G039082P06LogK : Rat) * L2.lo))) = N3.frac (688280688471) 1099511627776 := root129_rdn_cert (688280688471 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (122929780686146912064666986777444458373310054727835905828922849613827619439568934755013656841907433004668557916223631401072993712089218405620401758011392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((688280688473 : Int)-1) * 122929780686146912064666986777444458373310054727835905828922849613827619439568934755013656841907433004668557916223631401072993712089218405620401758011392000000000000000000000 < (76952523235758943112560394171003419221161797781853647813090522050609715548931395139534363856420257354383348980829038749893060855282720823571200713875476400332349417822561731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46612963634826341478959117198344767397554615001805718726116557490578435135634669550896661911380693871800294817821415236036947702157930054718258917821511780490794390054240255 rfl
  have hInt119 : (76952523235758943112560394171003419221161797781853647813090522050609715548931395139534363856420257354383348980829038749893060855282720823571200713875476400332349417822561731 : Int) * 1099511627776 ≤ (688280688473 : Int) * 122929780686146912064666986777444458373310054727835905828922849613827619439568934755013656841907433004668557916223631401072993712089218405620401758011392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76316817051320570585707869579099690975755439726030187102806292123249184303934265204116994930526739132868263098402216165036046009931288350902142840189880219509205609945759744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P06LogY) * q11EdgeS003G039082P06LogP6) / ((1 : Rat) - (q11EdgeS003G039082P06LogY ^ 2))))) + ((q11EdgeS003G039082P06LogUp - q11EdgeS003G039082P06LogDown) / q11EdgeS003G039082P06LogDown)) + ((q11EdgeS003G039082P06LogK : Rat) * L2.hi))) = N3.frac (688280688473) 1099511627776 := root129_rup_cert (688280688473 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G039082P06LogPositive.lo = N3.frac (688280688471) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G039082P06LogPositive.hi = N3.frac (688280688473) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (688280688471 : Int) * 1099511627776 = (688280688471 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P06LogY) * q11EdgeS003G039082P06LogP6) / ((1 : Rat) - (q11EdgeS003G039082P06LogY ^ 2))))) + ((q11EdgeS003G039082P06LogK : Rat) * L2.lo))) = q11EdgeS003G039082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (688280688473 : Int) * 1099511627776 = (688280688473 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G039082P06LogY * q11EdgeS003G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P06LogY) * q11EdgeS003G039082P06LogP6) / ((1 : Rat) - (q11EdgeS003G039082P06LogY ^ 2))))) + ((q11EdgeS003G039082P06LogUp - q11EdgeS003G039082P06LogDown) / q11EdgeS003G039082P06LogDown)) + ((q11EdgeS003G039082P06LogK : Rat) * L2.hi))) = q11EdgeS003G039082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G039082P06LogValue : QI := ⟨((688280688471 : Rat) / 1099511627776), ((688280688473 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082P06LogValue_exact : logI q11EdgeS003G039082P06LogArgument = q11EdgeS003G039082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082P06LogArgument q11EdgeS003G039082P06LogK q11EdgeS003G039082P06LogPositive q11EdgeS003G039082P06LogValue q11EdgeS003G039082P06LogK_exact q11EdgeS003G039082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P06LogArgument = N3.frac (52642168214964537603604604609178969624262081) (28149506860782284146139968527831702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt7 : (0 : Int) * 28149506860782284146139968527831702025000000 < (52642168214964537603604604609178969624262081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52642168214964537603604604609178969624262080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P06LogPositive.lo = N3.frac (688280688471) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G039082P06LogPositive.hi = N3.frac (688280688473) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G039082P06LogValue.lo = N3.frac (688280688471) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G039082P06LogValue.hi = N3.frac (688280688473) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (688280688471 : Int) * 1099511627776 = (688280688471 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G039082P06LogPositive.lo = q11EdgeS003G039082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (688280688473 : Int) * 1099511627776 = (688280688473 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G039082P06LogPositive.hi = q11EdgeS003G039082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082P06AtanMagnitude : Rat := ((6680486360316692822241 : Rat) / 2830772015650000000000)
def q11EdgeS003G039082P06AtanReduced : Rat := ((2830772015650000000000 : Rat) / 6680486360316692822241)
def q11EdgeS003G039082P06AtanRatio : Rat := ((-1018942329016692822241 : Rat) / 16191744736283385644482)
def q11EdgeS003G039082P06AtanDown : Rat := ((-69191983757 : Rat) / 1099511627776)
def q11EdgeS003G039082P06AtanUp : Rat := ((-17297995939 : Rat) / 274877906944)
def q11EdgeS003G039082P06AtanIndex : Nat := 2
theorem q11EdgeS003G039082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082P06AtanArgument = q11EdgeS003G039082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082P06AtanArgument = N3.frac (6680486360316692822241) (2830772015650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (0 : Int) * 2830772015650000000000 ≤ (6680486360316692822241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6680486360316692822241 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082P06AtanMagnitude = N3.frac (6680486360316692822241) (2830772015650000000000) := rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6680486360316692822241 : Int) * 2830772015650000000000 = (6680486360316692822241 : Int) * 2830772015650000000000 := rfl
  have hBridge11 : q11EdgeS003G039082P06AtanArgument = q11EdgeS003G039082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082P06AtanMagnitude = q11EdgeS003G039082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G039082P06AtanMagnitude = N3.frac (6680486360316692822241) (2830772015650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (1 : Int) * 2830772015650000000000 < (6680486360316692822241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3849714344666692822240 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6680486360316692822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6680486360316692822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2830772015650000000000 * (6680486360316692822241 : Int) = (2830772015650000000000 : Int) * 1 * (6680486360316692822241 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082P06AtanMagnitude) = N3.frac (2830772015650000000000) (6680486360316692822241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082P06AtanReduced = N3.frac (2830772015650000000000) (6680486360316692822241) := rfl
  have hInt14 : (6680486360316692822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6680486360316692822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2830772015650000000000 : Int) * 6680486360316692822241 = (2830772015650000000000 : Int) * 6680486360316692822241 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082P06AtanMagnitude) = q11EdgeS003G039082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082P06AtanIndex_exact : atIdx q11EdgeS003G039082P06AtanReduced = q11EdgeS003G039082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G039082P06AtanReduced = N3.frac (2830772015650000000000) (6680486360316692822241) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6680486360316692822241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6680486360316692822240 rfl
  have hInt12 : (1 : Int) * 6680486360316692822241 ≤ (2830772015650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15965689764883307177759 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (6680486360316692822241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6680486360316692822240 rfl
  have hInt24 : (3 : Int) * 6680486360316692822241 ≤ (2830772015650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2604717044249921533277 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (6680486360316692822241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6680486360316692822240 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2830772015650000000000 : Int) * 8 < (5 : Int) * 6680486360316692822241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10756255676383464111204 rfl
  have hBridge37 : q11EdgeS003G039082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G039082P06AtanIndex]
theorem q11EdgeS003G039082P06AtanRatio_exact : (q11EdgeS003G039082P06AtanReduced - (q11EdgeS003G039082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082P06AtanReduced * ((q11EdgeS003G039082P06AtanIndex : Rat) / 4)) = q11EdgeS003G039082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G039082P06AtanReduced = N3.frac (2830772015650000000000) (6680486360316692822241) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G039082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G039082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G039082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6680486360316692822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13360972720633385644482 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2830772015650000000000 : Int) * 2 - (1 : Int) * 6680486360316692822241) * (13360972720633385644482 : Int) = (-1018942329016692822241 : Int) * 6680486360316692822241 * 2 := rfl
  have hBridge16 : (q11EdgeS003G039082P06AtanReduced - ((q11EdgeS003G039082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1018942329016692822241) (13360972720633385644482) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6680486360316692822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6680486360316692822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2830772015650000000000 : Int) * (1 : Int) * (6680486360316692822241 : Int) = (1415386007825000000000 : Int) * 6680486360316692822241 * 2 := rfl
  have hBridge22 : (q11EdgeS003G039082P06AtanReduced * ((q11EdgeS003G039082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1415386007825000000000) (6680486360316692822241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6680486360316692822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6680486360316692822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6680486360316692822241 + (1415386007825000000000 : Int) * 1) * (6680486360316692822241 : Int) = (8095872368141692822241 : Int) * 1 * 6680486360316692822241 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082P06AtanReduced * ((q11EdgeS003G039082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8095872368141692822241) (6680486360316692822241) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13360972720633385644482 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6680486360316692822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16191744736283385644482 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8095872368141692822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1018942329016692822241 : Int) * 6680486360316692822241 * (16191744736283385644482 : Int) = (-1018942329016692822241 : Int) * 13360972720633385644482 * (8095872368141692822241 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P06AtanReduced - ((q11EdgeS003G039082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P06AtanReduced * ((q11EdgeS003G039082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1018942329016692822241) (16191744736283385644482) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082P06AtanRatio = N3.frac (-1018942329016692822241) (16191744736283385644482) := rfl
  have hInt35 : (16191744736283385644482 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (16191744736283385644482 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1018942329016692822241 : Int) * 16191744736283385644482 = (-1018942329016692822241 : Int) * 16191744736283385644482 := rfl
  have hBridge38 : ((q11EdgeS003G039082P06AtanReduced - ((q11EdgeS003G039082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P06AtanReduced * ((q11EdgeS003G039082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082P06AtanDown_exact : rdn q11EdgeS003G039082P06AtanRatio = q11EdgeS003G039082P06AtanDown := by
  have hBridge1 : q11EdgeS003G039082P06AtanRatio = N3.frac (-1018942329016692822241) (16191744736283385644482) := rfl
  have hInt2 : 0 < (16191744736283385644482 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-69191983757 : Int) * 16191744736283385644482 ≤ (-1018942329016692822241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3397785603588194512858 rfl
  have hInt4 : (-1018942329016692822241 : Int) * 1099511627776 < ((-69191983757 : Int)+1) * 16191744736283385644482 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12793959132695191131623 rfl
  have hBridge5 : (rdn q11EdgeS003G039082P06AtanRatio) = N3.frac (-69191983757) 1099511627776 := root129_rdn_cert (-69191983757 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-69191983757 : Int) * 1099511627776 = (-69191983757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082P06AtanRatio) = q11EdgeS003G039082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082P06AtanUp_exact : rup q11EdgeS003G039082P06AtanRatio = q11EdgeS003G039082P06AtanUp := by
  have hBridge1 : q11EdgeS003G039082P06AtanRatio = N3.frac (-1018942329016692822241) (16191744736283385644482) := rfl
  have hInt2 : 0 < (16191744736283385644482 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-69191983756 : Int)-1) * 16191744736283385644482 < (-1018942329016692822241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3397785603588194512857 rfl
  have hInt4 : (-1018942329016692822241 : Int) * 1099511627776 ≤ (-69191983756 : Int) * 16191744736283385644482 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12793959132695191131624 rfl
  have hBridge5 : (rup q11EdgeS003G039082P06AtanRatio) = N3.frac (-69191983756) 1099511627776 := root129_rup_cert (-69191983756 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P06AtanUp = N3.frac (-17297995939) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-69191983756 : Int) * 274877906944 = (-17297995939 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082P06AtanRatio) = q11EdgeS003G039082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082P06AtanH0 : Rat := ((8935712663454805094776689571146654713022397713629684404451515421905670887254761716299873301799989566628982496954614016719533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G039082P06AtanH1 : Rat := ((2461219584975635305813290270676962794631007739597168345273377835037662838560618695567468602380018843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G039082P06AtanH2 : Rat := ((1220972142340090998684347063333635176538650406360802462771138700779703589213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G039082P06AtanH3 : Rat := ((144244447842261759511326608695833190134505421873839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G039082P06AtanH4 : Rat := ((13255096240214860355252495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G039082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P06AtanP1 : Rat := ((4787530616228951835049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G039082P06AtanP2 : Rat := ((22920449401329567295825357663140304504832401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G039082P06AtanP3 : Rat := ((109732353246591853485378386694234774794450566840623035497142622649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G039082P06AtanP4 : Rat := ((525347000758908919857487632303947543144065372206055884017303960746153991235561099424801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G039082P06AtanP5 : Rat := ((2515114850277330848434452989332925749439004829871396871280381481846680089173292250997371953745884127331650249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G039082P06AtanP6 : Rat := ((12041189349034817687971185139958867542996277420311307602036867828857029731336302068850150982324776352875244473275026684326007777201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G039082P06AtanH6_exact : hsum (-q11EdgeS003G039082P06AtanDown ^ 2) 6 0 = q11EdgeS003G039082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69191983757 : Int) * (-69191983757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4787530616228951835049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06AtanDown ^ 2) = (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) := pow_two q11EdgeS003G039082P06AtanDown
  have hBridge8 : (q11EdgeS003G039082P06AtanDown ^ 2) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P06AtanDown ^ 2)) = N3.frac (-4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082P06AtanH5_exact : hsum (-q11EdgeS003G039082P06AtanDown ^ 2) 5 1 = q11EdgeS003G039082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69191983757 : Int) * (-69191983757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4787530616228951835049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06AtanDown ^ 2) = (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) := pow_two q11EdgeS003G039082P06AtanDown
  have hBridge8 : (q11EdgeS003G039082P06AtanDown ^ 2) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P06AtanDown ^ 2)) = N3.frac (-4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4787530616228951835049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH6)) = q11EdgeS003G039082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P06AtanDown ^ 2) 5 0 q11EdgeS003G039082P06AtanH6 q11EdgeS003G039082P06AtanH5 q11EdgeS003G039082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_701c8bfbcdcf3d2b : q11EdgeS003G039082P06AtanH4 = N3.frac (13255096240214860355252495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P06AtanH4_exact : hsum (-q11EdgeS003G039082P06AtanDown ^ 2) 4 2 = q11EdgeS003G039082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69191983757 : Int) * (-69191983757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4787530616228951835049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06AtanDown ^ 2) = (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) := pow_two q11EdgeS003G039082P06AtanDown
  have hBridge8 : (q11EdgeS003G039082P06AtanDown ^ 2) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P06AtanDown ^ 2)) = N3.frac (-4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P06AtanH4 = N3.frac (13255096240214860355252495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_701c8bfbcdcf3d2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4787530616228951835049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4787530616228951835049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH5) = N3.frac (-4787530616228951835049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4787530616228951835049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13255096240214860355252495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH5)) = N3.frac (13255096240214860355252495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13255096240214860355252495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13255096240214860355252495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH5)) = q11EdgeS003G039082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P06AtanDown ^ 2) 4 1 q11EdgeS003G039082P06AtanH5 q11EdgeS003G039082P06AtanH4 q11EdgeS003G039082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3e1232ec3ff9ddc3 : q11EdgeS003G039082P06AtanH3 = N3.frac (144244447842261759511326608695833190134505421873839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P06AtanH3_exact : hsum (-q11EdgeS003G039082P06AtanDown ^ 2) 3 3 = q11EdgeS003G039082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69191983757 : Int) * (-69191983757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4787530616228951835049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06AtanDown ^ 2) = (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) := pow_two q11EdgeS003G039082P06AtanDown
  have hBridge8 : (q11EdgeS003G039082P06AtanDown ^ 2) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P06AtanDown ^ 2)) = N3.frac (-4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P06AtanH3 = N3.frac (144244447842261759511326608695833190134505421873839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e1232ec3ff9ddc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P06AtanH4 = N3.frac (13255096240214860355252495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_701c8bfbcdcf3d2b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4787530616228951835049 : Int) * (13255096240214860355252495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-63459179071089912976884249011261258775985697255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH4) = N3.frac (-63459179071089912976884249011261258775985697255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-63459179071089912976884249011261258775985697255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144244447842261759511326608695833190134505421873839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH4)) = N3.frac (144244447842261759511326608695833190134505421873839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144244447842261759511326608695833190134505421873839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144244447842261759511326608695833190134505421873839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH4)) = q11EdgeS003G039082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P06AtanDown ^ 2) 3 2 q11EdgeS003G039082P06AtanH4 q11EdgeS003G039082P06AtanH3 q11EdgeS003G039082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b44b4016385bf0e5 : q11EdgeS003G039082P06AtanH2 = N3.frac (1220972142340090998684347063333635176538650406360802462771138700779703589213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P06AtanH2_exact : hsum (-q11EdgeS003G039082P06AtanDown ^ 2) 2 4 = q11EdgeS003G039082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69191983757 : Int) * (-69191983757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4787530616228951835049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06AtanDown ^ 2) = (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) := pow_two q11EdgeS003G039082P06AtanDown
  have hBridge8 : (q11EdgeS003G039082P06AtanDown ^ 2) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P06AtanDown ^ 2)) = N3.frac (-4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P06AtanH2 = N3.frac (1220972142340090998684347063333635176538650406360802462771138700779703589213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b44b4016385bf0e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P06AtanH3 = N3.frac (144244447842261759511326608695833190134505421873839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e1232ec3ff9ddc3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4787530616228951835049 : Int) * (144244447842261759511326608695833190134505421873839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-690574710265868343375620936241470985959186834800295041426879343216383111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH3) = N3.frac (-690574710265868343375620936241470985959186834800295041426879343216383111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-690574710265868343375620936241470985959186834800295041426879343216383111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220972142340090998684347063333635176538650406360802462771138700779703589213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH3)) = N3.frac (1220972142340090998684347063333635176538650406360802462771138700779703589213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220972142340090998684347063333635176538650406360802462771138700779703589213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220972142340090998684347063333635176538650406360802462771138700779703589213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH3)) = q11EdgeS003G039082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P06AtanDown ^ 2) 2 3 q11EdgeS003G039082P06AtanH3 q11EdgeS003G039082P06AtanH2 q11EdgeS003G039082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c1bc7a3bfd1c2780 : q11EdgeS003G039082P06AtanH1 = N3.frac (2461219584975635305813290270676962794631007739597168345273377835037662838560618695567468602380018843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P06AtanH1_exact : hsum (-q11EdgeS003G039082P06AtanDown ^ 2) 1 5 = q11EdgeS003G039082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69191983757 : Int) * (-69191983757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4787530616228951835049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06AtanDown ^ 2) = (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) := pow_two q11EdgeS003G039082P06AtanDown
  have hBridge8 : (q11EdgeS003G039082P06AtanDown ^ 2) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P06AtanDown ^ 2)) = N3.frac (-4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P06AtanH1 = N3.frac (2461219584975635305813290270676962794631007739597168345273377835037662838560618695567468602380018843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1bc7a3bfd1c2780
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P06AtanH2 = N3.frac (1220972142340090998684347063333635176538650406360802462771138700779703589213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b44b4016385bf0e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4787530616228951835049 : Int) * (1220972142340090998684347063333635176538650406360802462771138700779703589213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5845441513015839352959799948869897735115983724765604015455221997000944716021139709052608031726437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH2) = N3.frac (-5845441513015839352959799948869897735115983724765604015455221997000944716021139709052608031726437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5845441513015839352959799948869897735115983724765604015455221997000944716021139709052608031726437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461219584975635305813290270676962794631007739597168345273377835037662838560618695567468602380018843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH2)) = N3.frac (2461219584975635305813290270676962794631007739597168345273377835037662838560618695567468602380018843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461219584975635305813290270676962794631007739597168345273377835037662838560618695567468602380018843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461219584975635305813290270676962794631007739597168345273377835037662838560618695567468602380018843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH2)) = q11EdgeS003G039082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P06AtanDown ^ 2) 1 4 q11EdgeS003G039082P06AtanH2 q11EdgeS003G039082P06AtanH1 q11EdgeS003G039082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ace80ef7aeda7904 : q11EdgeS003G039082P06AtanH0 = N3.frac (8935712663454805094776689571146654713022397713629684404451515421905670887254761716299873301799989566628982496954614016719533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P06AtanH0_exact : hsum (-q11EdgeS003G039082P06AtanDown ^ 2) 0 6 = q11EdgeS003G039082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69191983757 : Int) * (-69191983757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4787530616228951835049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P06AtanDown ^ 2) = (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) := pow_two q11EdgeS003G039082P06AtanDown
  have hBridge8 : (q11EdgeS003G039082P06AtanDown ^ 2) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P06AtanDown ^ 2)) = N3.frac (-4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P06AtanH0 = N3.frac (8935712663454805094776689571146654713022397713629684404451515421905670887254761716299873301799989566628982496954614016719533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ace80ef7aeda7904
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P06AtanH1 = N3.frac (2461219584975635305813290270676962794631007739597168345273377835037662838560618695567468602380018843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1bc7a3bfd1c2780
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4787530616228951835049 : Int) * (2461219584975635305813290270676962794631007739597168345273377835037662838560618695567468602380018843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11783164116333168381070359843781431530032858523575067506719248507673123033593023091847847315688019296421993930956047828307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH1) = N3.frac (-11783164116333168381070359843781431530032858523575067506719248507673123033593023091847847315688019296421993930956047828307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11783164116333168381070359843781431530032858523575067506719248507673123033593023091847847315688019296421993930956047828307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935712663454805094776689571146654713022397713629684404451515421905670887254761716299873301799989566628982496954614016719533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH1)) = N3.frac (8935712663454805094776689571146654713022397713629684404451515421905670887254761716299873301799989566628982496954614016719533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935712663454805094776689571146654713022397713629684404451515421905670887254761716299873301799989566628982496954614016719533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935712663454805094776689571146654713022397713629684404451515421905670887254761716299873301799989566628982496954614016719533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P06AtanDown ^ 2)) * q11EdgeS003G039082P06AtanH1)) = q11EdgeS003G039082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P06AtanDown ^ 2) 0 5 q11EdgeS003G039082P06AtanH1 q11EdgeS003G039082P06AtanH0 q11EdgeS003G039082P06AtanH1_exact hBridge33
theorem q11EdgeS003G039082P06AtanP0_exact : (q11EdgeS003G039082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G039082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_39fc1a1d91d275c1 : q11EdgeS003G039082P06AtanP1 = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P06AtanP1_exact : (q11EdgeS003G039082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G039082P06AtanP1 = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39fc1a1d91d275c1
  have hBridge2 : q11EdgeS003G039082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69191983757 : Int) * (-69191983757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4787530616228951835049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P06AtanDown ^ 2) = (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) := pow_two q11EdgeS003G039082P06AtanDown
  have hBridge10 : (q11EdgeS003G039082P06AtanDown ^ 2) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4787530616228951835049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4787530616228951835049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P06AtanP0 * (q11EdgeS003G039082P06AtanDown ^ 2)) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4787530616228951835049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4787530616228951835049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P06AtanP0 * (q11EdgeS003G039082P06AtanDown ^ 2)) = q11EdgeS003G039082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P06AtanDown ^ 2) 0 q11EdgeS003G039082P06AtanP0 q11EdgeS003G039082P06AtanP1 q11EdgeS003G039082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cef1be9e7a3c8968 : q11EdgeS003G039082P06AtanP2 = N3.frac (22920449401329567295825357663140304504832401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P06AtanP2_exact : (q11EdgeS003G039082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G039082P06AtanP2 = N3.frac (22920449401329567295825357663140304504832401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cef1be9e7a3c8968
  have hBridge2 : q11EdgeS003G039082P06AtanP1 = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39fc1a1d91d275c1
  have hBridge3 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69191983757 : Int) * (-69191983757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4787530616228951835049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P06AtanDown ^ 2) = (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) := pow_two q11EdgeS003G039082P06AtanDown
  have hBridge10 : (q11EdgeS003G039082P06AtanDown ^ 2) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4787530616228951835049 : Int) * (4787530616228951835049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (22920449401329567295825357663140304504832401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P06AtanP1 * (q11EdgeS003G039082P06AtanDown ^ 2)) = N3.frac (22920449401329567295825357663140304504832401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22920449401329567295825357663140304504832401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (22920449401329567295825357663140304504832401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P06AtanP1 * (q11EdgeS003G039082P06AtanDown ^ 2)) = q11EdgeS003G039082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P06AtanDown ^ 2) 1 q11EdgeS003G039082P06AtanP1 q11EdgeS003G039082P06AtanP2 q11EdgeS003G039082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_52f2bfd8b43ed521 : q11EdgeS003G039082P06AtanP3 = N3.frac (109732353246591853485378386694234774794450566840623035497142622649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P06AtanP3_exact : (q11EdgeS003G039082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G039082P06AtanP3 = N3.frac (109732353246591853485378386694234774794450566840623035497142622649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52f2bfd8b43ed521
  have hBridge2 : q11EdgeS003G039082P06AtanP2 = N3.frac (22920449401329567295825357663140304504832401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cef1be9e7a3c8968
  have hBridge3 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69191983757 : Int) * (-69191983757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4787530616228951835049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P06AtanDown ^ 2) = (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) := pow_two q11EdgeS003G039082P06AtanDown
  have hBridge10 : (q11EdgeS003G039082P06AtanDown ^ 2) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22920449401329567295825357663140304504832401 : Int) * (4787530616228951835049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (109732353246591853485378386694234774794450566840623035497142622649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P06AtanP2 * (q11EdgeS003G039082P06AtanDown ^ 2)) = N3.frac (109732353246591853485378386694234774794450566840623035497142622649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109732353246591853485378386694234774794450566840623035497142622649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (109732353246591853485378386694234774794450566840623035497142622649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P06AtanP2 * (q11EdgeS003G039082P06AtanDown ^ 2)) = q11EdgeS003G039082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P06AtanDown ^ 2) 2 q11EdgeS003G039082P06AtanP2 q11EdgeS003G039082P06AtanP3 q11EdgeS003G039082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3bd9f7e75bb5641d : q11EdgeS003G039082P06AtanP4 = N3.frac (525347000758908919857487632303947543144065372206055884017303960746153991235561099424801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P06AtanP4_exact : (q11EdgeS003G039082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G039082P06AtanP4 = N3.frac (525347000758908919857487632303947543144065372206055884017303960746153991235561099424801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3bd9f7e75bb5641d
  have hBridge2 : q11EdgeS003G039082P06AtanP3 = N3.frac (109732353246591853485378386694234774794450566840623035497142622649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52f2bfd8b43ed521
  have hBridge3 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69191983757 : Int) * (-69191983757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4787530616228951835049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P06AtanDown ^ 2) = (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) := pow_two q11EdgeS003G039082P06AtanDown
  have hBridge10 : (q11EdgeS003G039082P06AtanDown ^ 2) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109732353246591853485378386694234774794450566840623035497142622649 : Int) * (4787530616228951835049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (525347000758908919857487632303947543144065372206055884017303960746153991235561099424801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P06AtanP3 * (q11EdgeS003G039082P06AtanDown ^ 2)) = N3.frac (525347000758908919857487632303947543144065372206055884017303960746153991235561099424801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (525347000758908919857487632303947543144065372206055884017303960746153991235561099424801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (525347000758908919857487632303947543144065372206055884017303960746153991235561099424801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P06AtanP3 * (q11EdgeS003G039082P06AtanDown ^ 2)) = q11EdgeS003G039082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P06AtanDown ^ 2) 3 q11EdgeS003G039082P06AtanP3 q11EdgeS003G039082P06AtanP4 q11EdgeS003G039082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_00c14681fed297d4 : q11EdgeS003G039082P06AtanP5 = N3.frac (2515114850277330848434452989332925749439004829871396871280381481846680089173292250997371953745884127331650249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P06AtanP5_exact : (q11EdgeS003G039082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G039082P06AtanP5 = N3.frac (2515114850277330848434452989332925749439004829871396871280381481846680089173292250997371953745884127331650249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_00c14681fed297d4
  have hBridge2 : q11EdgeS003G039082P06AtanP4 = N3.frac (525347000758908919857487632303947543144065372206055884017303960746153991235561099424801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3bd9f7e75bb5641d
  have hBridge3 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69191983757 : Int) * (-69191983757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4787530616228951835049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P06AtanDown ^ 2) = (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) := pow_two q11EdgeS003G039082P06AtanDown
  have hBridge10 : (q11EdgeS003G039082P06AtanDown ^ 2) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (525347000758908919857487632303947543144065372206055884017303960746153991235561099424801 : Int) * (4787530616228951835049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2515114850277330848434452989332925749439004829871396871280381481846680089173292250997371953745884127331650249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P06AtanP4 * (q11EdgeS003G039082P06AtanDown ^ 2)) = N3.frac (2515114850277330848434452989332925749439004829871396871280381481846680089173292250997371953745884127331650249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2515114850277330848434452989332925749439004829871396871280381481846680089173292250997371953745884127331650249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2515114850277330848434452989332925749439004829871396871280381481846680089173292250997371953745884127331650249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P06AtanP4 * (q11EdgeS003G039082P06AtanDown ^ 2)) = q11EdgeS003G039082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P06AtanDown ^ 2) 4 q11EdgeS003G039082P06AtanP4 q11EdgeS003G039082P06AtanP5 q11EdgeS003G039082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a4ff697ee403d591 : q11EdgeS003G039082P06AtanP6 = N3.frac (12041189349034817687971185139958867542996277420311307602036867828857029731336302068850150982324776352875244473275026684326007777201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P06AtanP6_exact : (q11EdgeS003G039082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G039082P06AtanP6 = N3.frac (12041189349034817687971185139958867542996277420311307602036867828857029731336302068850150982324776352875244473275026684326007777201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a4ff697ee403d591
  have hBridge2 : q11EdgeS003G039082P06AtanP5 = N3.frac (2515114850277330848434452989332925749439004829871396871280381481846680089173292250997371953745884127331650249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_00c14681fed297d4
  have hBridge3 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69191983757 : Int) * (-69191983757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4787530616228951835049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P06AtanDown ^ 2) = (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanDown) := pow_two q11EdgeS003G039082P06AtanDown
  have hBridge10 : (q11EdgeS003G039082P06AtanDown ^ 2) = N3.frac (4787530616228951835049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2515114850277330848434452989332925749439004829871396871280381481846680089173292250997371953745884127331650249 : Int) * (4787530616228951835049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12041189349034817687971185139958867542996277420311307602036867828857029731336302068850150982324776352875244473275026684326007777201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P06AtanP5 * (q11EdgeS003G039082P06AtanDown ^ 2)) = N3.frac (12041189349034817687971185139958867542996277420311307602036867828857029731336302068850150982324776352875244473275026684326007777201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12041189349034817687971185139958867542996277420311307602036867828857029731336302068850150982324776352875244473275026684326007777201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12041189349034817687971185139958867542996277420311307602036867828857029731336302068850150982324776352875244473275026684326007777201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P06AtanP5 * (q11EdgeS003G039082P06AtanDown ^ 2)) = q11EdgeS003G039082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P06AtanDown ^ 2) 5 q11EdgeS003G039082P06AtanP5 q11EdgeS003G039082P06AtanP6 q11EdgeS003G039082P06AtanP5_exact hBridge19
def q11EdgeS003G039082P06AtanSeries : QI := ⟨((-747454275504249083217793889592812063354413110795061637287059594015699639077471031708868584283198371947266298130890461603388558827236775509277316316421529994041 : Rat) / (3465 * 2 ^ 520)), ((-747454275493431780355896628517761904463898415518644179032527023048296324742410504713858301947921318945286907560537801122806901279658520281778772689484481887431 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G039082P06AtanShifted : QI := ⟨((454600161462846546153968177458836721585530910744509888652136118225125320451153237377112036702927532122872437538562788958077532464953983230881843111163275673799612785459248151 : Rat) / (330448150634765625 * 2 ^ 520)), ((90920032292775632909264066305007899893844937153991279259423726857475121901144428354215155522892053439045193019717383965342157177482221126882542661523017630029989476495199637 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS003G039082P06AtanPositive : QI := ⟨((265408782760462781398012374123690537905069413829576821631157539706718988163235597070532628287875444276134450457172663640969061521898272648611361522763366126023624673230123627 : Rat) / (66089630126953125 * 2 ^ 520)), ((1327043913803345525388085173912835533198838695323084431331985546940614839618526692041853434153181055119361045280842078025742472212199483469611146707234389549933349637215962089 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G039082P06AtanValue : QI := ⟨((321605938031 : Rat) / 274877906944), ((643211876063 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9c7af28e2db72981 : q11EdgeS003G039082P06AtanSeries.lo = N3.frac (-747454275504249083217793889592812063354413110795061637287059594015699639077471031708868584283198371947266298130890461603388558827236775509277316316421529994041) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5fe299ba8e50b562 : q11EdgeS003G039082P06AtanSeries.hi = N3.frac (-747454275493431780355896628517761904463898415518644179032527023048296324742410504713858301947921318945286907560537801122806901279658520281778772689484481887431) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P06AtanSeries_exact : atser q11EdgeS003G039082P06AtanRatio = q11EdgeS003G039082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082P06AtanRatio q11EdgeS003G039082P06AtanDown q11EdgeS003G039082P06AtanUp q11EdgeS003G039082P06AtanH0 q11EdgeS003G039082P06AtanP6 q11EdgeS003G039082P06AtanSeries
    q11EdgeS003G039082P06AtanDown_exact q11EdgeS003G039082P06AtanUp_exact q11EdgeS003G039082P06AtanH0_exact q11EdgeS003G039082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P06AtanDown = N3.frac (-69191983757) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082P06AtanUp = N3.frac (-17297995939) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G039082P06AtanH0 = N3.frac (8935712663454805094776689571146654713022397713629684404451515421905670887254761716299873301799989566628982496954614016719533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ace80ef7aeda7904
  have hBridge7 : q11EdgeS003G039082P06AtanP6 = N3.frac (12041189349034817687971185139958867542996277420311307602036867828857029731336302068850150982324776352875244473275026684326007777201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a4ff697ee403d591
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-69191983757 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69191983756 rfl
  have hBridge11 : q11EdgeS003G039082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-69191983757 : Int) * (8935712663454805094776689571146654713022397713629684404451515421905670887254761716299873301799989566628982496954614016719533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-618279685466984081621389550349010628768333238978659060825845473566532182017119250995126275639302836956962026174720955011062453760625481 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanH0) = N3.frac (-618279685466984081621389550349010628768333238978659060825845473566532182017119250995126275639302836956962026174720955011062453760625481) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G039082P06AtanDown) = N3.frac (69191983757) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-69191983757) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (69191983757 : Int) * (12041189349034817687971185139958867542996277420311307602036867828857029731336302068850150982324776352875244473275026684326007777201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (833153777853378509093558536488073734683112926377645857483565578929431457045887486652325142436013519506801615842249666935626696612747266924157 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G039082P06AtanDown) * q11EdgeS003G039082P06AtanP6) = N3.frac (833153777853378509093558536488073734683112926377645857483565578929431457045887486652325142436013519506801615842249666935626696612747266924157) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (833153777853378509093558536488073734683112926377645857483565578929431457045887486652325142436013519506801615842249666935626696612747266924157 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (64088752142567577622581425883697979591008686644434296729505044533033189003529806665563472495077963038984739680173051302740515124057482071089 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G039082P06AtanDown) * q11EdgeS003G039082P06AtanP6) / (13 : Rat)) = N3.frac (64088752142567577622581425883697979591008686644434296729505044533033189003529806665563472495077963038984739680173051302740515124057482071089) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-618279685466984081621389550349010628768333238978659060825845473566532182017119250995126275639302836956962026174720955011062453760625481 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (64088752142567577622581425883697979591008686644434296729505044533033189003529806665563472495077963038984739680173051302740515124057482071089 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-747454275504249083217793889592812063354413110795061637287059594015699639077471031708868584283198371947266298130890461603388558827236775509277316316421529994041 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanH0) - (((-q11EdgeS003G039082P06AtanDown) * q11EdgeS003G039082P06AtanP6) / (13 : Rat))) = N3.frac (-747454275504249083217793889592812063354413110795061637287059594015699639077471031708868584283198371947266298130890461603388558827236775509277316316421529994041) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-618279685466984081621389550349010628768333238978659060825845473566532182017119250995126275639302836956962026174720955011062453760625481 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (64088752142567577622581425883697979591008686644434296729505044533033189003529806665563472495077963038984739680173051302740515124057482071089 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-747454275504248639082741541599499138865131736768063071596861148086023303607512417788868789821638179592401907240606601439142575227991247517507506598070777347271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanH0) + (((-q11EdgeS003G039082P06AtanDown) * q11EdgeS003G039082P06AtanP6) / (13 : Rat))) = N3.frac (-747454275504248639082741541599499138865131736768063071596861148086023303607512417788868789821638179592401907240606601439142575227991247517507506598070777347271) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-17297995939 : Int) * 1099511627776 - (-69191983757 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G039082P06AtanUp - q11EdgeS003G039082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-747454275504248639082741541599499138865131736768063071596861148086023303607512417788868789821638179592401907240606601439142575227991247517507506598070777347271 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-747454275493431780355896628517761904463898415518644179032527023048296324742410504713858301947921318945286907560537801122806901279658520281778772689484481887431 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanH0) + (((-q11EdgeS003G039082P06AtanDown) * q11EdgeS003G039082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P06AtanUp - q11EdgeS003G039082P06AtanDown)) = N3.frac (-747454275493431780355896628517761904463898415518644179032527023048296324742410504713858301947921318945286907560537801122806901279658520281778772689484481887431) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G039082P06AtanSeries.lo = N3.frac (-747454275504249083217793889592812063354413110795061637287059594015699639077471031708868584283198371947266298130890461603388558827236775509277316316421529994041) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c7af28e2db72981
  have hBridge53 : q11EdgeS003G039082P06AtanSeries.hi = N3.frac (-747454275493431780355896628517761904463898415518644179032527023048296324742410504713858301947921318945286907560537801122806901279658520281778772689484481887431) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fe299ba8e50b562
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-747454275504249083217793889592812063354413110795061637287059594015699639077471031708868584283198371947266298130890461603388558827236775509277316316421529994041 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-747454275504249083217793889592812063354413110795061637287059594015699639077471031708868584283198371947266298130890461603388558827236775509277316316421529994041 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanH0) - (((-q11EdgeS003G039082P06AtanDown) * q11EdgeS003G039082P06AtanP6) / (13 : Rat))) = q11EdgeS003G039082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-747454275493431780355896628517761904463898415518644179032527023048296324742410504713858301947921318945286907560537801122806901279658520281778772689484481887431 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-747454275493431780355896628517761904463898415518644179032527023048296324742410504713858301947921318945286907560537801122806901279658520281778772689484481887431 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G039082P06AtanDown * q11EdgeS003G039082P06AtanH0) + (((-q11EdgeS003G039082P06AtanDown) * q11EdgeS003G039082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P06AtanUp - q11EdgeS003G039082P06AtanDown)) = q11EdgeS003G039082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c0b4e58434ce17b6 : q11EdgeS003G039082P06AtanShifted.lo = N3.frac (454600161462846546153968177458836721585530910744509888652136118225125320451153237377112036702927532122872437538562788958077532464953983230881843111163275673799612785459248151) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_caa115afbb6c191b : q11EdgeS003G039082P06AtanShifted.hi = N3.frac (90920032292775632909264066305007899893844937153991279259423726857475121901144428354215155522892053439045193019717383965342157177482221126882542661523017630029989476495199637) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P06AtanShifted_exact : atanS q11EdgeS003G039082P06AtanReduced = q11EdgeS003G039082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082P06AtanReduced q11EdgeS003G039082P06AtanRatio q11EdgeS003G039082P06AtanIndex q11EdgeS003G039082P06AtanSeries q11EdgeS003G039082P06AtanShifted
    q11EdgeS003G039082P06AtanIndex_exact q11EdgeS003G039082P06AtanRatio_exact q11EdgeS003G039082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G039082P06AtanSeries.lo = N3.frac (-747454275504249083217793889592812063354413110795061637287059594015699639077471031708868584283198371947266298130890461603388558827236775509277316316421529994041) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c7af28e2db72981
  have hBridge9 : q11EdgeS003G039082P06AtanSeries.hi = N3.frac (-747454275493431780355896628517761904463898415518644179032527023048296324742410504713858301947921318945286907560537801122806901279658520281778772689484481887431) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fe299ba8e50b562
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-747454275504249083217793889592812063354413110795061637287059594015699639077471031708868584283198371947266298130890461603388558827236775509277316316421529994041 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (454600161462846546153968177458836721585530910744509888652136118225125320451153237377112036702927532122872437538562788958077532464953983230881843111163275673799612785459248151 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G039082P06AtanSeries.lo) = N3.frac (454600161462846546153968177458836721585530910744509888652136118225125320451153237377112036702927532122872437538562788958077532464953983230881843111163275673799612785459248151) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-747454275493431780355896628517761904463898415518644179032527023048296324742410504713858301947921318945286907560537801122806901279658520281778772689484481887431 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (90920032292775632909264066305007899893844937153991279259423726857475121901144428354215155522892053439045193019717383965342157177482221126882542661523017630029989476495199637 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G039082P06AtanSeries.hi) = N3.frac (90920032292775632909264066305007899893844937153991279259423726857475121901144428354215155522892053439045193019717383965342157177482221126882542661523017630029989476495199637) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G039082P06AtanShifted.lo = N3.frac (454600161462846546153968177458836721585530910744509888652136118225125320451153237377112036702927532122872437538562788958077532464953983230881843111163275673799612785459248151) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0b4e58434ce17b6
  have hBridge21 : q11EdgeS003G039082P06AtanShifted.hi = N3.frac (90920032292775632909264066305007899893844937153991279259423726857475121901144428354215155522892053439045193019717383965342157177482221126882542661523017630029989476495199637) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_caa115afbb6c191b
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (454600161462846546153968177458836721585530910744509888652136118225125320451153237377112036702927532122872437538562788958077532464953983230881843111163275673799612785459248151 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (454600161462846546153968177458836721585530910744509888652136118225125320451153237377112036702927532122872437538562788958077532464953983230881843111163275673799612785459248151 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G039082P06AtanSeries.lo) = q11EdgeS003G039082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (90920032292775632909264066305007899893844937153991279259423726857475121901144428354215155522892053439045193019717383965342157177482221126882542661523017630029989476495199637 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (90920032292775632909264066305007899893844937153991279259423726857475121901144428354215155522892053439045193019717383965342157177482221126882542661523017630029989476495199637 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G039082P06AtanSeries.hi) = q11EdgeS003G039082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G039082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dfccd58996df14d5 : q11EdgeS003G039082P06AtanPositive.lo = N3.frac (265408782760462781398012374123690537905069413829576821631157539706718988163235597070532628287875444276134450457172663640969061521898272648611361522763366126023624673230123627) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_64c63d01f5282ec3 : q11EdgeS003G039082P06AtanPositive.hi = N3.frac (1327043913803345525388085173912835533198838695323084431331985546940614839618526692041853434153181055119361045280842078025742472212199483469611146707234389549933349637215962089) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P06AtanPositive_exact : atanP q11EdgeS003G039082P06AtanMagnitude = q11EdgeS003G039082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082P06AtanMagnitude q11EdgeS003G039082P06AtanReduced q11EdgeS003G039082P06AtanShifted q11EdgeS003G039082P06AtanPositive
    q11EdgeS003G039082P06AtanReduced_exact q11EdgeS003G039082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P06AtanMagnitude = N3.frac (6680486360316692822241) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (1 : Int) * 2830772015650000000000 < (6680486360316692822241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3849714344666692822240 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082P06AtanShifted.lo = N3.frac (454600161462846546153968177458836721585530910744509888652136118225125320451153237377112036702927532122872437538562788958077532464953983230881843111163275673799612785459248151) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0b4e58434ce17b6
  have hBridge24 : q11EdgeS003G039082P06AtanShifted.hi = N3.frac (90920032292775632909264066305007899893844937153991279259423726857475121901144428354215155522892053439045193019717383965342157177482221126882542661523017630029989476495199637) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_caa115afbb6c191b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) - (90920032292775632909264066305007899893844937153991279259423726857475121901144428354215155522892053439045193019717383965342157177482221126882542661523017630029989476495199637 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (265408782760462781398012374123690537905069413829576821631157539706718988163235597070532628287875444276134450457172663640969061521898272648611361522763366126023624673230123627 : Int) * 100000000000000000000 * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P06AtanShifted.hi) = N3.frac (265408782760462781398012374123690537905069413829576821631157539706718988163235597070532628287875444276134450457172663640969061521898272648611361522763366126023624673230123627) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (454600161462846546153968177458836721585530910744509888652136118225125320451153237377112036702927532122872437538562788958077532464953983230881843111163275673799612785459248151 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1327043913803345525388085173912835533198838695323084431331985546940614839618526692041853434153181055119361045280842078025742472212199483469611146707234389549933349637215962089 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P06AtanShifted.lo) = N3.frac (1327043913803345525388085173912835533198838695323084431331985546940614839618526692041853434153181055119361045280842078025742472212199483469611146707234389549933349637215962089) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082P06AtanPositive.lo = N3.frac (265408782760462781398012374123690537905069413829576821631157539706718988163235597070532628287875444276134450457172663640969061521898272648611361522763366126023624673230123627) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfccd58996df14d5
  have hBridge46 : q11EdgeS003G039082P06AtanPositive.hi = N3.frac (1327043913803345525388085173912835533198838695323084431331985546940614839618526692041853434153181055119361045280842078025742472212199483469611146707234389549933349637215962089) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64c63d01f5282ec3
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (265408782760462781398012374123690537905069413829576821631157539706718988163235597070532628287875444276134450457172663640969061521898272648611361522763366126023624673230123627 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (265408782760462781398012374123690537905069413829576821631157539706718988163235597070532628287875444276134450457172663640969061521898272648611361522763366126023624673230123627 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P06AtanShifted.hi) = q11EdgeS003G039082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1327043913803345525388085173912835533198838695323084431331985546940614839618526692041853434153181055119361045280842078025742472212199483469611146707234389549933349637215962089 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1327043913803345525388085173912835533198838695323084431331985546940614839618526692041853434153181055119361045280842078025742472212199483469611146707234389549933349637215962089 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P06AtanShifted.lo) = q11EdgeS003G039082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082P06AtanValue_exact : atanI q11EdgeS003G039082P06AtanArgument = q11EdgeS003G039082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082P06AtanArgument q11EdgeS003G039082P06AtanMagnitude q11EdgeS003G039082P06AtanPositive q11EdgeS003G039082P06AtanValue
    q11EdgeS003G039082P06AtanMagnitude_exact q11EdgeS003G039082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P06AtanArgument = N3.frac (6680486360316692822241) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (0 : Int) * 2830772015650000000000 ≤ (6680486360316692822241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6680486360316692822241 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P06AtanPositive.lo = N3.frac (265408782760462781398012374123690537905069413829576821631157539706718988163235597070532628287875444276134450457172663640969061521898272648611361522763366126023624673230123627) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfccd58996df14d5
  have hBridge10 : q11EdgeS003G039082P06AtanPositive.hi = N3.frac (1327043913803345525388085173912835533198838695323084431331985546940614839618526692041853434153181055119361045280842078025742472212199483469611146707234389549933349637215962089) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64c63d01f5282ec3
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1286423752124 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (265408782760462781398012374123690537905069413829576821631157539706718988163235597070532628287875444276134450457172663640969061521898272648611361522763366126023624673230123627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 182124701476112182179253114436936931780970682270492075300030555245196094375607797088728041850031460238666471019360774201973689096761510189171227972755275494929320960487063552 rfl
  have hInt13 : (265408782760462781398012374123690537905069413829576821631157539706718988163235597070532628287875444276134450457172663640969061521898272648611361522763366126023624673230123627 : Int) * 1099511627776 < ((1286423752124 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44721267651090449412660931553215689467642611520292314611161536563865977715236149564682575548153697851889976190679138718965066781868347549424438989188481305070679039512936447 rfl
  have hBridge14 : (rdn q11EdgeS003G039082P06AtanPositive.lo) = N3.frac (1286423752124) 1099511627776 := root129_rdn_cert (1286423752124 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1286423752126 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1327043913803345525388085173912835533198838695323084431331985546940614839618526692041853434153181055119361045280842078025742472212199483469611146707234389549933349637215962089 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 910670085798819418924119107002442910061583240741093187575529834573889495223817697348952861034214124538352524266991979431788274202529538572290139840485291923461545326295384063 rfl
  have hInt17 : (1327043913803345525388085173912835533198838695323084431331985546940614839618526692041853434153181055119361045280842078025742472212199483469611146707234389549933349637215962089 : Int) * 1099511627776 ≤ (1286423752126 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 223559759837193739035451122948320196181483228212828761980430624471420865230402035918100225956711665914429711783207585172905505190619750120688194969233492076538454673704615936 rfl
  have hBridge18 : (rup q11EdgeS003G039082P06AtanPositive.hi) = N3.frac (1286423752126) 1099511627776 := root129_rup_cert (1286423752126 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082P06AtanValue.lo = N3.frac (321605938031) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G039082P06AtanValue.hi = N3.frac (643211876063) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286423752124 : Int) * 274877906944 = (321605938031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082P06AtanPositive.lo) = q11EdgeS003G039082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1286423752126 : Int) * 549755813888 = (643211876063 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082P06AtanPositive.hi) = q11EdgeS003G039082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082P06 : EV := ⟨⟨((-264752773883 : Rat) / 1099511627776), ((-264752773879 : Rat) / 1099511627776)⟩, ⟨((688280688471 : Rat) / 2199023255552), ((688280688473 : Rat) / 2199023255552)⟩, ⟨((321605938031 : Rat) / 274877906944), ((643211876063 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G039082P06AtU_exact : edge q11EdgeS003G039082P06U q11EdgeS003G039082Y = q11EdgeS003G039082P06 := by
  refine q11Edge082_exact q11EdgeS003G039082P06U q11EdgeS003G039082Y q11EdgeS003G039082P06LogArgument q11EdgeS003G039082P06AtanArgument q11EdgeS003G039082P06LogValue q11EdgeS003G039082P06AtanValue q11EdgeS003G039082P06
    q11EdgeS003G039082P06LogArgument_exact q11EdgeS003G039082P06AtanArgument_exact q11EdgeS003G039082P06LogValue_exact q11EdgeS003G039082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P06U = N3.frac (6680486360316692822241) (5305610884788130045000) := rfl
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
  have hInt18 : (0 : Int) * 5305610884788130045000 ≤ (6680486360316692822241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6680486360316692822241 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082P06LogValue.lo = N3.frac (688280688471) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G039082P06LogValue.hi = N3.frac (688280688473) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (688280688471 : Int) * (2199023255552 : Int) = (688280688471 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P06LogValue.lo) = N3.frac (688280688471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (688280688473 : Int) * (2199023255552 : Int) = (688280688473 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P06LogValue.hi) = N3.frac (688280688473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082P06AtanValue.lo = N3.frac (321605938031) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G039082P06AtanValue.hi = N3.frac (643211876063) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((688280688471 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1510742567081 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1510742567081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6680486360316692822241 : Int) * (-1510742567081 : Int) * (11667161720558920925322244259840000 : Int) = (-10092495113334446842408495151248521 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10092495113334446842408495151248521) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2278742523546664243227000832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (321605938031 : Int) * (2278742523546664243227000832 : Int) = (1422489202257848222164296875 : Int) * 1061122176957626009 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082P06AtanValue.lo) = N3.frac (1422489202257848222164296875) (2278742523546664243227000832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2278742523546664243227000832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10092495113334446842408495151248521 : Int) * 2278742523546664243227000832 + (1422489202257848222164296875 : Int) * 11667161720558920925322244259840000) * (11667161720558920925322244259840000 : Int) = (-2809350397774263944927295151248521 : Int) * 11667161720558920925322244259840000 * 2278742523546664243227000832 := rfl
  have hBridge57 : ((q11EdgeS003G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P06AtanValue.lo)) = N3.frac (-2809350397774263944927295151248521) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((688280688473 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1510742567079 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1510742567079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6680486360316692822241 : Int) * (-1510742567079 : Int) * (11667161720558920925322244259840000 : Int) = (-10092495113321085869687861765604039 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10092495113321085869687861765604039) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (643211876063 : Int) * (4557485047093328486454001664 : Int) = (2844978404520119525603046875 : Int) * 1061122176957626009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082P06AtanValue.hi) = N3.frac (2844978404520119525603046875) (4557485047093328486454001664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10092495113321085869687861765604039 : Int) * 4557485047093328486454001664 + (2844978404520119525603046875 : Int) * 11667161720558920925322244259840000) * (11667161720558920925322244259840000 : Int) = (-2809350397749579884144061765604039 : Int) * 11667161720558920925322244259840000 * 4557485047093328486454001664 := rfl
  have hBridge77 : ((q11EdgeS003G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P06AtanValue.hi)) = N3.frac (-2809350397749579884144061765604039) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11667161720558920925322244259840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-264752773883 : Int) * 11667161720558920925322244259840000 ≤ (-2809350397774263944927295151248521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9595186633039753713460774336200704 rfl
  have hInt80 : (-2809350397774263944927295151248521 : Int) * 1099511627776 < ((-264752773883 : Int)+1) * 11667161720558920925322244259840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2071975087519167211861469923639295 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P06AtanValue.lo))) = N3.frac (-264752773883) 1099511627776 := root129_rdn_cert (-264752773883 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11667161720558920925322244259840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-264752773879 : Int)-1) * 11667161720558920925322244259840000 < (-2809350397749579884144061765604039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734113323257656275965996209012735 rfl
  have hInt84 : (-2809350397749579884144061765604039 : Int) * 1099511627776 ≤ (-264752773879 : Int) * 11667161720558920925322244259840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9933048397301264649356248050827264 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P06AtanValue.hi))) = N3.frac (-264752773879) 1099511627776 := root129_rup_cert (-264752773879 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082P06.g.lo = N3.frac (-264752773883) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-264752773883 : Int) * 1099511627776 = (-264752773883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P06AtanValue.lo))) = q11EdgeS003G039082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082P06.g.hi = N3.frac (-264752773879) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-264752773879 : Int) * 1099511627776 = (-264752773879 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P06AtanValue.hi))) = q11EdgeS003G039082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082P06.l.lo = N3.frac (688280688471) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (688280688471 : Int) * 2199023255552 = (688280688471 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P06LogValue.lo) = q11EdgeS003G039082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082P06.l.hi = N3.frac (688280688473) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (688280688473 : Int) * 2199023255552 = (688280688473 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P06LogValue.hi) = q11EdgeS003G039082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082P06.a.lo = N3.frac (321605938031) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (321605938031 : Int) * 274877906944 = (321605938031 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G039082P06AtanValue.lo = q11EdgeS003G039082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082P06.a.hi = N3.frac (643211876063) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (643211876063 : Int) * 549755813888 = (643211876063 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G039082P06AtanValue.hi = q11EdgeS003G039082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082P06_exact : edge (q11EdgeS003G039082X - pinnedEdge 6) q11EdgeS003G039082Y = q11EdgeS003G039082P06 := by
  rw [q11EdgeS003G039082P06U_exact]
  exact q11EdgeS003G039082P06AtU_exact

end Li2Lean.P0.Q11Data
end
