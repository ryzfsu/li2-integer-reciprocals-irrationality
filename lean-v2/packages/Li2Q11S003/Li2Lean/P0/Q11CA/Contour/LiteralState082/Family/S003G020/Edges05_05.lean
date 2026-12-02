/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G020.Coordinates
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
def q11EdgeS003G020082P05U : Rat := ((945032152661560571197 : Rat) / 636795598262231202500)
def q11EdgeS003G020082P05LogArgument : Rat := ((931746580093497280634868891250500906012809 : Rat) / 405508633966152954889258393564596006250000)
def q11EdgeS003G020082P05AtanArgument : Rat := ((945032152661560571197 : Rat) / 196623524862500000000)
theorem q11EdgeS003G020082P05U_exact : q11EdgeS003G020082X - pinnedEdge 5 = q11EdgeS003G020082P05U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 32 - (28 : Int) * 1273591196524462405000) * (636795598262231202500 : Int) = (945032152661560571197 : Int) * 1273591196524462405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G020082X - pinnedEdge 5) = N3.frac (945032152661560571197) (636795598262231202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082P05U = N3.frac (945032152661560571197) (636795598262231202500) := rfl
  have hInt9 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (945032152661560571197 : Int) * 636795598262231202500 = (945032152661560571197 : Int) * 636795598262231202500 := rfl
  have hBridge12 : (q11EdgeS003G020082X - pinnedEdge 5) = q11EdgeS003G020082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082P05LogArgument_exact : q11EdgeS003G020082P05U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082P05LogArgument := by
  have hBridge1 : q11EdgeS003G020082P05U = N3.frac (945032152661560571197) (636795598262231202500) := rfl
  have hInt2 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945032152661560571197 : Int) * (945032152661560571197 : Int) * (405508633966152954889258393564596006250000 : Int) = (893085769564143124990962641250500906012809 : Int) * 636795598262231202500 * 636795598262231202500 := rfl
  have hBridge6 : (q11EdgeS003G020082P05U * q11EdgeS003G020082P05U) = N3.frac (893085769564143124990962641250500906012809) (405508633966152954889258393564596006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05U ^ 2) = (q11EdgeS003G020082P05U * q11EdgeS003G020082P05U) := pow_two q11EdgeS003G020082P05U
  have hBridge8 : (q11EdgeS003G020082P05U ^ 2) = N3.frac (893085769564143124990962641250500906012809) (405508633966152954889258393564596006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt10 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64881381434584472782281342970335361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78649409945000000 : Int) * (78649409945000000 : Int) * (64881381434584472782281342970335361 : Int) = (6185729684696664903025000000000000 : Int) * 254718239304892481 * 254718239304892481 := rfl
  have hBridge14 : (q11EdgeS003G020082Y * q11EdgeS003G020082Y) = N3.frac (6185729684696664903025000000000000) (64881381434584472782281342970335361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G020082Y ^ 2) = (q11EdgeS003G020082Y * q11EdgeS003G020082Y) := pow_two q11EdgeS003G020082Y
  have hBridge16 : (q11EdgeS003G020082Y ^ 2) = N3.frac (6185729684696664903025000000000000) (64881381434584472782281342970335361) := hBridge15.trans hBridge14
  have hInt17 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64881381434584472782281342970335361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((893085769564143124990962641250500906012809 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 405508633966152954889258393564596006250000) * (405508633966152954889258393564596006250000 : Int) = (931746580093497280634868891250500906012809 : Int) * 405508633966152954889258393564596006250000 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082P05U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (931746580093497280634868891250500906012809) (405508633966152954889258393564596006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082P05LogArgument = N3.frac (931746580093497280634868891250500906012809) (405508633966152954889258393564596006250000) := rfl
  have hInt23 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (931746580093497280634868891250500906012809 : Int) * 405508633966152954889258393564596006250000 = (931746580093497280634868891250500906012809 : Int) * 405508633966152954889258393564596006250000 := rfl
  have hBridge26 : ((q11EdgeS003G020082P05U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082P05AtanArgument_exact : q11EdgeS003G020082P05U / q11EdgeS003G020082Y = q11EdgeS003G020082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G020082P05U = N3.frac (945032152661560571197) (636795598262231202500) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (196623524862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (945032152661560571197 : Int) * 254718239304892481 * (196623524862500000000 : Int) = (945032152661560571197 : Int) * 636795598262231202500 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082P05U / q11EdgeS003G020082Y) = N3.frac (945032152661560571197) (196623524862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082P05AtanArgument = N3.frac (945032152661560571197) (196623524862500000000) := rfl
  have hInt10 : (196623524862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (196623524862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (945032152661560571197 : Int) * 196623524862500000000 = (945032152661560571197 : Int) * 196623524862500000000 := rfl
  have hBridge13 : (q11EdgeS003G020082P05U / q11EdgeS003G020082Y) = q11EdgeS003G020082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082P05LogK : Int := 1
def q11EdgeS003G020082P05LogDown : Rat := ((1263186666253 : Rat) / 1099511627776)
def q11EdgeS003G020082P05LogUp : Rat := ((631593333127 : Rat) / 549755813888)
def q11EdgeS003G020082P05LogY : Rat := ((163675038477 : Rat) / 2362698294029)
theorem q11EdgeS003G020082P05LogK_exact : logRed q11EdgeS003G020082P05LogArgument = q11EdgeS003G020082P05LogK := by
  have hBridge1 : q11EdgeS003G020082P05LogArgument = N3.frac (931746580093497280634868891250500906012809) (405508633966152954889258393564596006250000) := rfl
  have hInt2 : (405508633966152954889258393564596006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-106281201822386155548198240785995533709911 : Int) * 931746580093497280634868891250500906012809 + (244204778965324524740645930561994786318505 : Int) * 405508633966152954889258393564596006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082P05LogArgument.num = (931746580093497280634868891250500906012809 : Int) ∧ q11EdgeS003G020082P05LogArgument.den = (405508633966152954889258393564596006250000 : Nat) := N3.canonical hInt2 (-106281201822386155548198240785995533709911) (244204778965324524740645930561994786318505) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 931746580093497280634868891250500906012809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (931746580093497280634868891250500906012809 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 931746580093497280634868891250500906012809 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 405508633966152954889258393564596006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (405508633966152954889258393564596006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 405508633966152954889258393564596006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (811017267932305909778516787129192012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (931746580093497280634868891250500906012809 : Int) * 1 * (811017267932305909778516787129192012500000 : Int) = (931746580093497280634868891250500906012809 : Int) * 405508633966152954889258393564596006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082P05LogArgument / pow2z (1 : Int)) = N3.frac (931746580093497280634868891250500906012809) (811017267932305909778516787129192012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (811017267932305909778516787129192012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 811017267932305909778516787129192012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (931746580093497280634868891250500906012809 : Int) * 3 ≤ (4 : Int) * 811017267932305909778516787129192012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 448829331448731797209460474765265331961573 rfl
  have hBridge42 : (q11EdgeS003G020082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (811017267932305909778516787129192012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 811017267932305909778516787129192012499999 rfl
  have hInt45 : (2 : Int) * 811017267932305909778516787129192012500000 ≤ (931746580093497280634868891250500906012809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1173205204415880022347573099493118693038427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G020082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G020082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 931746580093497280634868891250500906012809 : Int) - (Nat.log2 405508633966152954889258393564596006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G020082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G020082P05LogDown_exact : rdn (q11EdgeS003G020082P05LogArgument / pow2z q11EdgeS003G020082P05LogK) = q11EdgeS003G020082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G020082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P05LogArgument = N3.frac (931746580093497280634868891250500906012809) (405508633966152954889258393564596006250000) := rfl
  have hInt10 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (811017267932305909778516787129192012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (931746580093497280634868891250500906012809 : Int) * 1 * (811017267932305909778516787129192012500000 : Int) = (931746580093497280634868891250500906012809 : Int) * 405508633966152954889258393564596006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P05LogArgument / pow2z q11EdgeS003G020082P05LogK) = N3.frac (931746580093497280634868891250500906012809) (811017267932305909778516787129192012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (811017267932305909778516787129192012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1263186666253 : Int) * 811017267932305909778516787129192012500000 ≤ (931746580093497280634868891250500906012809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 296768651379363390462058658115505333682784 rfl
  have hInt18 : (931746580093497280634868891250500906012809 : Int) * 1099511627776 < ((1263186666253 : Int)+1) * 811017267932305909778516787129192012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514248616552942519316458129013686678817215 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082P05LogArgument / pow2z q11EdgeS003G020082P05LogK)) = N3.frac (1263186666253) 1099511627776 := root129_rdn_cert (1263186666253 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P05LogDown = N3.frac (1263186666253) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1263186666253 : Int) * 1099511627776 = (1263186666253 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082P05LogArgument / pow2z q11EdgeS003G020082P05LogK)) = q11EdgeS003G020082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P05LogUp_exact : rup (q11EdgeS003G020082P05LogArgument / pow2z q11EdgeS003G020082P05LogK) = q11EdgeS003G020082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G020082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P05LogArgument = N3.frac (931746580093497280634868891250500906012809) (405508633966152954889258393564596006250000) := rfl
  have hInt10 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (811017267932305909778516787129192012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (931746580093497280634868891250500906012809 : Int) * 1 * (811017267932305909778516787129192012500000 : Int) = (931746580093497280634868891250500906012809 : Int) * 405508633966152954889258393564596006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P05LogArgument / pow2z q11EdgeS003G020082P05LogK) = N3.frac (931746580093497280634868891250500906012809) (811017267932305909778516787129192012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (811017267932305909778516787129192012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1263186666254 : Int)-1) * 811017267932305909778516787129192012500000 < (931746580093497280634868891250500906012809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296768651379363390462058658115505333682783 rfl
  have hInt18 : (931746580093497280634868891250500906012809 : Int) * 1099511627776 ≤ (1263186666254 : Int) * 811017267932305909778516787129192012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 514248616552942519316458129013686678817216 rfl
  have hBridge19 : (rup (q11EdgeS003G020082P05LogArgument / pow2z q11EdgeS003G020082P05LogK)) = N3.frac (1263186666254) 1099511627776 := root129_rup_cert (1263186666254 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P05LogUp = N3.frac (631593333127) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1263186666254 : Int) * 549755813888 = (631593333127 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082P05LogArgument / pow2z q11EdgeS003G020082P05LogK)) = q11EdgeS003G020082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P05LogY_exact : logCoordinate q11EdgeS003G020082P05LogDown = q11EdgeS003G020082P05LogY := by
  have hBridge1 : q11EdgeS003G020082P05LogDown = N3.frac (1263186666253) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1263186666253 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (163675038477 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082P05LogDown - (1 : Rat)) = N3.frac (163675038477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1263186666253 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2362698294029 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082P05LogDown + (1 : Rat)) = N3.frac (2362698294029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163675038477 : Int) * 1099511627776 * (2362698294029 : Int) = (163675038477 : Int) * 1099511627776 * (2362698294029 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082P05LogDown - (1 : Rat)) / (q11EdgeS003G020082P05LogDown + (1 : Rat))) = N3.frac (163675038477) (2362698294029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082P05LogDown = ((q11EdgeS003G020082P05LogDown - (1 : Rat)) / (q11EdgeS003G020082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082P05LogDown = N3.frac (163675038477) (2362698294029) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hInt23 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163675038477 : Int) * 2362698294029 = (163675038477 : Int) * 2362698294029 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082P05LogDown = q11EdgeS003G020082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082P05LogH0 : Rat := ((2090449007552382249872490574452964287470763122385993195832418011175006192688223596036891849632130291888588277711787423430076012 : Rat) / 2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385)
def q11EdgeS003G020082P05LogH1 : Rat := ((374955618138028111760599976546391395484146304526345616965626009766361548376996514786171200184156228289 : Rat) / 1121626149787101264323949756399889523533426463421550145639996774453246095487689673456325794089304009955)
def q11EdgeS003G020082P05LogH2 : Rat := ((13441014090808608980858643545150529687030994480014021956403435849235133040992 : Rat) / 66974631969311231250359607780740255338929712626526561236929035106655258838585)
def q11EdgeS003G020082P05LogH3 : Rat := ((344072607555784464777617032069287659253982350758695 : Rat) / 2399516805992500890377778384730271425318709615188637)
def q11EdgeS003G020082P05LogH4 : Rat := ((61646881178667043181897012 : Rat) / 552651979632147146768231259)
def q11EdgeS003G020082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P05LogP1 : Rat := ((26789518220447430479529 : Rat) / 5582343228607546937052841)
def q11EdgeS003G020082P05LogP2 : Rat := ((717678286483684862367251159070771550888061841 : Rat) / 31162555921980531043867251749743784744398826171281)
def q11EdgeS003G020082P05LogP3 : Rat := ((19226255532174166492994613414446450284182006243018099555320036552889 : Rat) / 173960083037172029221713266962961702179038214614354704511503987290013659321)
def q11EdgeS003G020082P05LogP4 : Rat := ((515062122890158042209700474830076055201657785310230539203846877156948964755500933440309281 : Rat) / 971104891590563865215540914631938981414222046252424368519477726799347268820510539789026661549180961)
def q11EdgeS003G020082P05LogP5 : Rat := ((13798266125828222423088268071423455991039216937943687800078992791871703533055452933121306668674404513295899208649 : Rat) / 5421040815838250144130357873143650398091567710784700772342324535359362614734076528626918623067302698453414633537186728160201)
def q11EdgeS003G020082P05LogP6 : Rat := ((369648901788457742022883784778686989711604355829264138415796698104683680530173919427446811279075218766082778435538473123975073694246321 : Rat) / 30262110490299787578757090402615856301394218734936583161392448417845272399186014852041150658402882369979517559261122057802047106410348246757050181041)
theorem q11EdgeS003G020082P05LogH6_exact : hsum (q11EdgeS003G020082P05LogY ^ 2) 6 0 = q11EdgeS003G020082P05LogH6 := by
  have hBridge1 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hInt2 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163675038477 : Int) * (163675038477 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 2362698294029 * 2362698294029 := rfl
  have hBridge6 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05LogY ^ 2) = (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) := pow_two q11EdgeS003G020082P05LogY
  have hBridge8 : (q11EdgeS003G020082P05LogY ^ 2) = N3.frac (26789518220447430479529) (5582343228607546937052841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082P05LogH5_exact : hsum (q11EdgeS003G020082P05LogY ^ 2) 5 1 = q11EdgeS003G020082P05LogH5 := by
  have hBridge1 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hInt2 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163675038477 : Int) * (163675038477 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 2362698294029 * 2362698294029 := rfl
  have hBridge6 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05LogY ^ 2) = (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) := pow_two q11EdgeS003G020082P05LogY
  have hBridge8 : (q11EdgeS003G020082P05LogY ^ 2) = N3.frac (26789518220447430479529) (5582343228607546937052841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26789518220447430479529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5582343228607546937052841 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH6)) = q11EdgeS003G020082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P05LogY ^ 2) 5 0 q11EdgeS003G020082P05LogH6 q11EdgeS003G020082P05LogH5 q11EdgeS003G020082P05LogH6_exact hBridge32
theorem q11EdgeS003G020082P05LogH4_exact : hsum (q11EdgeS003G020082P05LogY ^ 2) 4 2 = q11EdgeS003G020082P05LogH4 := by
  have hBridge1 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hInt2 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163675038477 : Int) * (163675038477 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 2362698294029 * 2362698294029 := rfl
  have hBridge6 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05LogY ^ 2) = (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) := pow_two q11EdgeS003G020082P05LogY
  have hBridge8 : (q11EdgeS003G020082P05LogY ^ 2) = N3.frac (26789518220447430479529) (5582343228607546937052841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P05LogH4 = N3.frac (61646881178667043181897012) (552651979632147146768231259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61405775514683016307581251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26789518220447430479529 : Int) * (1 : Int) * (61405775514683016307581251 : Int) = (26789518220447430479529 : Int) * 5582343228607546937052841 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH5) = N3.frac (26789518220447430479529) (61405775514683016307581251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61405775514683016307581251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (552651979632147146768231259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61405775514683016307581251 + (26789518220447430479529 : Int) * 9) * (552651979632147146768231259 : Int) = (61646881178667043181897012 : Int) * 9 * 61405775514683016307581251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH5)) = N3.frac (61646881178667043181897012) (552651979632147146768231259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (552651979632147146768231259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (552651979632147146768231259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61646881178667043181897012 : Int) * 552651979632147146768231259 = (61646881178667043181897012 : Int) * 552651979632147146768231259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH5)) = q11EdgeS003G020082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P05LogY ^ 2) 4 1 q11EdgeS003G020082P05LogH5 q11EdgeS003G020082P05LogH4 q11EdgeS003G020082P05LogH5_exact hBridge32
theorem q11EdgeS003G020082P05LogH3_exact : hsum (q11EdgeS003G020082P05LogY ^ 2) 3 3 = q11EdgeS003G020082P05LogH3 := by
  have hBridge1 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hInt2 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163675038477 : Int) * (163675038477 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 2362698294029 * 2362698294029 := rfl
  have hBridge6 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05LogY ^ 2) = (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) := pow_two q11EdgeS003G020082P05LogY
  have hBridge8 : (q11EdgeS003G020082P05LogY ^ 2) = N3.frac (26789518220447430479529) (5582343228607546937052841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P05LogH3 = N3.frac (344072607555784464777617032069287659253982350758695) (2399516805992500890377778384730271425318709615188637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P05LogH4 = N3.frac (61646881178667043181897012) (552651979632147146768231259) := rfl
  have hInt19 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (552651979632147146768231259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (342788115141785841482539769247181632188387087884091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26789518220447430479529 : Int) * (61646881178667043181897012 : Int) * (342788115141785841482539769247181632188387087884091 : Int) = (183498916285517613582466117443718152227894696372 : Int) * 5582343228607546937052841 * 552651979632147146768231259 := rfl
  have hBridge23 : ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH4) = N3.frac (183498916285517613582466117443718152227894696372) (342788115141785841482539769247181632188387087884091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (342788115141785841482539769247181632188387087884091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2399516805992500890377778384730271425318709615188637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 342788115141785841482539769247181632188387087884091 + (183498916285517613582466117443718152227894696372 : Int) * 7) * (2399516805992500890377778384730271425318709615188637 : Int) = (344072607555784464777617032069287659253982350758695 : Int) * 7 * 342788115141785841482539769247181632188387087884091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH4)) = N3.frac (344072607555784464777617032069287659253982350758695) (2399516805992500890377778384730271425318709615188637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2399516805992500890377778384730271425318709615188637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2399516805992500890377778384730271425318709615188637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (344072607555784464777617032069287659253982350758695 : Int) * 2399516805992500890377778384730271425318709615188637 = (344072607555784464777617032069287659253982350758695 : Int) * 2399516805992500890377778384730271425318709615188637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH4)) = q11EdgeS003G020082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P05LogY ^ 2) 3 2 q11EdgeS003G020082P05LogH4 q11EdgeS003G020082P05LogH3 q11EdgeS003G020082P05LogH4_exact hBridge32
theorem q11EdgeS003G020082P05LogH2_exact : hsum (q11EdgeS003G020082P05LogY ^ 2) 2 4 = q11EdgeS003G020082P05LogH2 := by
  have hBridge1 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hInt2 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163675038477 : Int) * (163675038477 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 2362698294029 * 2362698294029 := rfl
  have hBridge6 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05LogY ^ 2) = (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) := pow_two q11EdgeS003G020082P05LogY
  have hBridge8 : (q11EdgeS003G020082P05LogY ^ 2) = N3.frac (26789518220447430479529) (5582343228607546937052841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P05LogH2 = N3.frac (13441014090808608980858643545150529687030994480014021956403435849235133040992) (66974631969311231250359607780740255338929712626526561236929035106655258838585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P05LogH3 = N3.frac (344072607555784464777617032069287659253982350758695) (2399516805992500890377778384730271425318709615188637) := rfl
  have hInt19 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2399516805992500890377778384730271425318709615188637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13394926393862246250071921556148051067785942525305312247385807021331051767717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26789518220447430479529 : Int) * (344072607555784464777617032069287659253982350758695 : Int) * (13394926393862246250071921556148051067785942525305312247385807021331051767717 : Int) = (9217539389272546157344397800495723849010390941741941803525765580816254655 : Int) * 5582343228607546937052841 * 2399516805992500890377778384730271425318709615188637 := rfl
  have hBridge23 : ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH3) = N3.frac (9217539389272546157344397800495723849010390941741941803525765580816254655) (13394926393862246250071921556148051067785942525305312247385807021331051767717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13394926393862246250071921556148051067785942525305312247385807021331051767717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66974631969311231250359607780740255338929712626526561236929035106655258838585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13394926393862246250071921556148051067785942525305312247385807021331051767717 + (9217539389272546157344397800495723849010390941741941803525765580816254655 : Int) * 5) * (66974631969311231250359607780740255338929712626526561236929035106655258838585 : Int) = (13441014090808608980858643545150529687030994480014021956403435849235133040992 : Int) * 5 * 13394926393862246250071921556148051067785942525305312247385807021331051767717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH3)) = N3.frac (13441014090808608980858643545150529687030994480014021956403435849235133040992) (66974631969311231250359607780740255338929712626526561236929035106655258838585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66974631969311231250359607780740255338929712626526561236929035106655258838585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66974631969311231250359607780740255338929712626526561236929035106655258838585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13441014090808608980858643545150529687030994480014021956403435849235133040992 : Int) * 66974631969311231250359607780740255338929712626526561236929035106655258838585 = (13441014090808608980858643545150529687030994480014021956403435849235133040992 : Int) * 66974631969311231250359607780740255338929712626526561236929035106655258838585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH3)) = q11EdgeS003G020082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P05LogY ^ 2) 2 3 q11EdgeS003G020082P05LogH3 q11EdgeS003G020082P05LogH2 q11EdgeS003G020082P05LogH3_exact hBridge32
theorem q11EdgeS003G020082P05LogH1_exact : hsum (q11EdgeS003G020082P05LogY ^ 2) 1 5 = q11EdgeS003G020082P05LogH1 := by
  have hBridge1 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hInt2 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163675038477 : Int) * (163675038477 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 2362698294029 * 2362698294029 := rfl
  have hBridge6 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05LogY ^ 2) = (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) := pow_two q11EdgeS003G020082P05LogY
  have hBridge8 : (q11EdgeS003G020082P05LogY ^ 2) = N3.frac (26789518220447430479529) (5582343228607546937052841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P05LogH1 = N3.frac (374955618138028111760599976546391395484146304526345616965626009766361548376996514786171200184156228289) (1121626149787101264323949756399889523533426463421550145639996774453246095487689673456325794089304009955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P05LogH2 = N3.frac (13441014090808608980858643545150529687030994480014021956403435849235133040992) (66974631969311231250359607780740255338929712626526561236929035106655258838585) := rfl
  have hInt19 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66974631969311231250359607780740255338929712626526561236929035106655258838585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (373875383262367088107983252133296507844475487807183381879998924817748698495896557818775264696434669985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26789518220447430479529 : Int) * (13441014090808608980858643545150529687030994480014021956403435849235133040992 : Int) * (373875383262367088107983252133296507844475487807183381879998924817748698495896557818775264696434669985 : Int) = (360078291887007884205574804364962546556938906387411695209028316204283293699985655798645162573852768 : Int) * 5582343228607546937052841 * 66974631969311231250359607780740255338929712626526561236929035106655258838585 := rfl
  have hBridge23 : ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH2) = N3.frac (360078291887007884205574804364962546556938906387411695209028316204283293699985655798645162573852768) (373875383262367088107983252133296507844475487807183381879998924817748698495896557818775264696434669985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (373875383262367088107983252133296507844475487807183381879998924817748698495896557818775264696434669985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1121626149787101264323949756399889523533426463421550145639996774453246095487689673456325794089304009955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 373875383262367088107983252133296507844475487807183381879998924817748698495896557818775264696434669985 + (360078291887007884205574804364962546556938906387411695209028316204283293699985655798645162573852768 : Int) * 3) * (1121626149787101264323949756399889523533426463421550145639996774453246095487689673456325794089304009955 : Int) = (374955618138028111760599976546391395484146304526345616965626009766361548376996514786171200184156228289 : Int) * 3 * 373875383262367088107983252133296507844475487807183381879998924817748698495896557818775264696434669985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH2)) = N3.frac (374955618138028111760599976546391395484146304526345616965626009766361548376996514786171200184156228289) (1121626149787101264323949756399889523533426463421550145639996774453246095487689673456325794089304009955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1121626149787101264323949756399889523533426463421550145639996774453246095487689673456325794089304009955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1121626149787101264323949756399889523533426463421550145639996774453246095487689673456325794089304009955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (374955618138028111760599976546391395484146304526345616965626009766361548376996514786171200184156228289 : Int) * 1121626149787101264323949756399889523533426463421550145639996774453246095487689673456325794089304009955 = (374955618138028111760599976546391395484146304526345616965626009766361548376996514786171200184156228289 : Int) * 1121626149787101264323949756399889523533426463421550145639996774453246095487689673456325794089304009955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH2)) = q11EdgeS003G020082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P05LogY ^ 2) 1 4 q11EdgeS003G020082P05LogH2 q11EdgeS003G020082P05LogH1 q11EdgeS003G020082P05LogH2_exact hBridge32
theorem q11EdgeS003G020082P05LogH0_exact : hsum (q11EdgeS003G020082P05LogY ^ 2) 0 6 = q11EdgeS003G020082P05LogH0 := by
  have hBridge1 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hInt2 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163675038477 : Int) * (163675038477 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 2362698294029 * 2362698294029 := rfl
  have hBridge6 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05LogY ^ 2) = (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) := pow_two q11EdgeS003G020082P05LogY
  have hBridge8 : (q11EdgeS003G020082P05LogY ^ 2) = N3.frac (26789518220447430479529) (5582343228607546937052841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P05LogH0 = N3.frac (2090449007552382249872490574452964287470763122385993195832418011175006192688223596036891849632130291888588277711787423430076012) (2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P05LogH1 = N3.frac (374955618138028111760599976546391395484146304526345616965626009766361548376996514786171200184156228289) (1121626149787101264323949756399889523533426463421550145639996774453246095487689673456325794089304009955) := rfl
  have hInt19 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1121626149787101264323949756399889523533426463421550145639996774453246095487689673456325794089304009955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26789518220447430479529 : Int) * (374955618138028111760599976546391395484146304526345616965626009766361548376996514786171200184156228289 : Int) * (2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385 : Int) = (3348293454655944382302793292658884205509553733883398480623065061651586015604132515528179751218752984023643799970533088398627 : Int) * 5582343228607546937052841 * 1121626149787101264323949756399889523533426463421550145639996774453246095487689673456325794089304009955 := rfl
  have hBridge23 : ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH1) = N3.frac (3348293454655944382302793292658884205509553733883398480623065061651586015604132515528179751218752984023643799970533088398627) (2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385 + (3348293454655944382302793292658884205509553733883398480623065061651586015604132515528179751218752984023643799970533088398627 : Int) * 1) * (2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385 : Int) = (2090449007552382249872490574452964287470763122385993195832418011175006192688223596036891849632130291888588277711787423430076012 : Int) * 1 * 2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH1)) = N3.frac (2090449007552382249872490574452964287470763122385993195832418011175006192688223596036891849632130291888588277711787423430076012) (2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2090449007552382249872490574452964287470763122385993195832418011175006192688223596036891849632130291888588277711787423430076012 : Int) * 2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385 = (2090449007552382249872490574452964287470763122385993195832418011175006192688223596036891849632130291888588277711787423430076012 : Int) * 2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P05LogY ^ 2) * q11EdgeS003G020082P05LogH1)) = q11EdgeS003G020082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P05LogY ^ 2) 0 5 q11EdgeS003G020082P05LogH1 q11EdgeS003G020082P05LogH0 q11EdgeS003G020082P05LogH1_exact hBridge32
theorem q11EdgeS003G020082P05LogP0_exact : (q11EdgeS003G020082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P05LogP0 := by
  have hBridge1 : q11EdgeS003G020082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082P05LogP1_exact : (q11EdgeS003G020082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P05LogP1 := by
  have hBridge1 : q11EdgeS003G020082P05LogP1 = N3.frac (26789518220447430479529) (5582343228607546937052841) := rfl
  have hBridge2 : q11EdgeS003G020082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hInt4 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163675038477 : Int) * (163675038477 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 2362698294029 * 2362698294029 := rfl
  have hBridge8 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P05LogY ^ 2) = (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) := pow_two q11EdgeS003G020082P05LogY
  have hBridge10 : (q11EdgeS003G020082P05LogY ^ 2) = N3.frac (26789518220447430479529) (5582343228607546937052841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26789518220447430479529 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 1 * 5582343228607546937052841 := rfl
  have hBridge15 : (q11EdgeS003G020082P05LogP0 * (q11EdgeS003G020082P05LogY ^ 2)) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26789518220447430479529 : Int) * 5582343228607546937052841 = (26789518220447430479529 : Int) * 5582343228607546937052841 := rfl
  have hBridge19 : (q11EdgeS003G020082P05LogP0 * (q11EdgeS003G020082P05LogY ^ 2)) = q11EdgeS003G020082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P05LogY ^ 2) 0 q11EdgeS003G020082P05LogP0 q11EdgeS003G020082P05LogP1 q11EdgeS003G020082P05LogP0_exact hBridge19
theorem q11EdgeS003G020082P05LogP2_exact : (q11EdgeS003G020082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P05LogP2 := by
  have hBridge1 : q11EdgeS003G020082P05LogP2 = N3.frac (717678286483684862367251159070771550888061841) (31162555921980531043867251749743784744398826171281) := rfl
  have hBridge2 : q11EdgeS003G020082P05LogP1 = N3.frac (26789518220447430479529) (5582343228607546937052841) := rfl
  have hBridge3 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hInt4 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163675038477 : Int) * (163675038477 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 2362698294029 * 2362698294029 := rfl
  have hBridge8 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P05LogY ^ 2) = (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) := pow_two q11EdgeS003G020082P05LogY
  have hBridge10 : (q11EdgeS003G020082P05LogY ^ 2) = N3.frac (26789518220447430479529) (5582343228607546937052841) := hBridge9.trans hBridge8
  have hInt11 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31162555921980531043867251749743784744398826171281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26789518220447430479529 : Int) * (26789518220447430479529 : Int) * (31162555921980531043867251749743784744398826171281 : Int) = (717678286483684862367251159070771550888061841 : Int) * 5582343228607546937052841 * 5582343228607546937052841 := rfl
  have hBridge15 : (q11EdgeS003G020082P05LogP1 * (q11EdgeS003G020082P05LogY ^ 2)) = N3.frac (717678286483684862367251159070771550888061841) (31162555921980531043867251749743784744398826171281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31162555921980531043867251749743784744398826171281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31162555921980531043867251749743784744398826171281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (717678286483684862367251159070771550888061841 : Int) * 31162555921980531043867251749743784744398826171281 = (717678286483684862367251159070771550888061841 : Int) * 31162555921980531043867251749743784744398826171281 := rfl
  have hBridge19 : (q11EdgeS003G020082P05LogP1 * (q11EdgeS003G020082P05LogY ^ 2)) = q11EdgeS003G020082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P05LogY ^ 2) 1 q11EdgeS003G020082P05LogP1 q11EdgeS003G020082P05LogP2 q11EdgeS003G020082P05LogP1_exact hBridge19
theorem q11EdgeS003G020082P05LogP3_exact : (q11EdgeS003G020082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P05LogP3 := by
  have hBridge1 : q11EdgeS003G020082P05LogP3 = N3.frac (19226255532174166492994613414446450284182006243018099555320036552889) (173960083037172029221713266962961702179038214614354704511503987290013659321) := rfl
  have hBridge2 : q11EdgeS003G020082P05LogP2 = N3.frac (717678286483684862367251159070771550888061841) (31162555921980531043867251749743784744398826171281) := rfl
  have hBridge3 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hInt4 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163675038477 : Int) * (163675038477 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 2362698294029 * 2362698294029 := rfl
  have hBridge8 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P05LogY ^ 2) = (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) := pow_two q11EdgeS003G020082P05LogY
  have hBridge10 : (q11EdgeS003G020082P05LogY ^ 2) = N3.frac (26789518220447430479529) (5582343228607546937052841) := hBridge9.trans hBridge8
  have hInt11 : (31162555921980531043867251749743784744398826171281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (173960083037172029221713266962961702179038214614354704511503987290013659321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (717678286483684862367251159070771550888061841 : Int) * (26789518220447430479529 : Int) * (173960083037172029221713266962961702179038214614354704511503987290013659321 : Int) = (19226255532174166492994613414446450284182006243018099555320036552889 : Int) * 31162555921980531043867251749743784744398826171281 * 5582343228607546937052841 := rfl
  have hBridge15 : (q11EdgeS003G020082P05LogP2 * (q11EdgeS003G020082P05LogY ^ 2)) = N3.frac (19226255532174166492994613414446450284182006243018099555320036552889) (173960083037172029221713266962961702179038214614354704511503987290013659321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (173960083037172029221713266962961702179038214614354704511503987290013659321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (173960083037172029221713266962961702179038214614354704511503987290013659321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19226255532174166492994613414446450284182006243018099555320036552889 : Int) * 173960083037172029221713266962961702179038214614354704511503987290013659321 = (19226255532174166492994613414446450284182006243018099555320036552889 : Int) * 173960083037172029221713266962961702179038214614354704511503987290013659321 := rfl
  have hBridge19 : (q11EdgeS003G020082P05LogP2 * (q11EdgeS003G020082P05LogY ^ 2)) = q11EdgeS003G020082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P05LogY ^ 2) 2 q11EdgeS003G020082P05LogP2 q11EdgeS003G020082P05LogP3 q11EdgeS003G020082P05LogP2_exact hBridge19
theorem q11EdgeS003G020082P05LogP4_exact : (q11EdgeS003G020082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P05LogP4 := by
  have hBridge1 : q11EdgeS003G020082P05LogP4 = N3.frac (515062122890158042209700474830076055201657785310230539203846877156948964755500933440309281) (971104891590563865215540914631938981414222046252424368519477726799347268820510539789026661549180961) := rfl
  have hBridge2 : q11EdgeS003G020082P05LogP3 = N3.frac (19226255532174166492994613414446450284182006243018099555320036552889) (173960083037172029221713266962961702179038214614354704511503987290013659321) := rfl
  have hBridge3 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hInt4 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163675038477 : Int) * (163675038477 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 2362698294029 * 2362698294029 := rfl
  have hBridge8 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P05LogY ^ 2) = (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) := pow_two q11EdgeS003G020082P05LogY
  have hBridge10 : (q11EdgeS003G020082P05LogY ^ 2) = N3.frac (26789518220447430479529) (5582343228607546937052841) := hBridge9.trans hBridge8
  have hInt11 : (173960083037172029221713266962961702179038214614354704511503987290013659321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (971104891590563865215540914631938981414222046252424368519477726799347268820510539789026661549180961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19226255532174166492994613414446450284182006243018099555320036552889 : Int) * (26789518220447430479529 : Int) * (971104891590563865215540914631938981414222046252424368519477726799347268820510539789026661549180961 : Int) = (515062122890158042209700474830076055201657785310230539203846877156948964755500933440309281 : Int) * 173960083037172029221713266962961702179038214614354704511503987290013659321 * 5582343228607546937052841 := rfl
  have hBridge15 : (q11EdgeS003G020082P05LogP3 * (q11EdgeS003G020082P05LogY ^ 2)) = N3.frac (515062122890158042209700474830076055201657785310230539203846877156948964755500933440309281) (971104891590563865215540914631938981414222046252424368519477726799347268820510539789026661549180961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971104891590563865215540914631938981414222046252424368519477726799347268820510539789026661549180961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (971104891590563865215540914631938981414222046252424368519477726799347268820510539789026661549180961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (515062122890158042209700474830076055201657785310230539203846877156948964755500933440309281 : Int) * 971104891590563865215540914631938981414222046252424368519477726799347268820510539789026661549180961 = (515062122890158042209700474830076055201657785310230539203846877156948964755500933440309281 : Int) * 971104891590563865215540914631938981414222046252424368519477726799347268820510539789026661549180961 := rfl
  have hBridge19 : (q11EdgeS003G020082P05LogP3 * (q11EdgeS003G020082P05LogY ^ 2)) = q11EdgeS003G020082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P05LogY ^ 2) 3 q11EdgeS003G020082P05LogP3 q11EdgeS003G020082P05LogP4 q11EdgeS003G020082P05LogP3_exact hBridge19
theorem q11EdgeS003G020082P05LogP5_exact : (q11EdgeS003G020082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P05LogP5 := by
  have hBridge1 : q11EdgeS003G020082P05LogP5 = N3.frac (13798266125828222423088268071423455991039216937943687800078992791871703533055452933121306668674404513295899208649) (5421040815838250144130357873143650398091567710784700772342324535359362614734076528626918623067302698453414633537186728160201) := rfl
  have hBridge2 : q11EdgeS003G020082P05LogP4 = N3.frac (515062122890158042209700474830076055201657785310230539203846877156948964755500933440309281) (971104891590563865215540914631938981414222046252424368519477726799347268820510539789026661549180961) := rfl
  have hBridge3 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hInt4 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163675038477 : Int) * (163675038477 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 2362698294029 * 2362698294029 := rfl
  have hBridge8 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P05LogY ^ 2) = (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) := pow_two q11EdgeS003G020082P05LogY
  have hBridge10 : (q11EdgeS003G020082P05LogY ^ 2) = N3.frac (26789518220447430479529) (5582343228607546937052841) := hBridge9.trans hBridge8
  have hInt11 : (971104891590563865215540914631938981414222046252424368519477726799347268820510539789026661549180961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5421040815838250144130357873143650398091567710784700772342324535359362614734076528626918623067302698453414633537186728160201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (515062122890158042209700474830076055201657785310230539203846877156948964755500933440309281 : Int) * (26789518220447430479529 : Int) * (5421040815838250144130357873143650398091567710784700772342324535359362614734076528626918623067302698453414633537186728160201 : Int) = (13798266125828222423088268071423455991039216937943687800078992791871703533055452933121306668674404513295899208649 : Int) * 971104891590563865215540914631938981414222046252424368519477726799347268820510539789026661549180961 * 5582343228607546937052841 := rfl
  have hBridge15 : (q11EdgeS003G020082P05LogP4 * (q11EdgeS003G020082P05LogY ^ 2)) = N3.frac (13798266125828222423088268071423455991039216937943687800078992791871703533055452933121306668674404513295899208649) (5421040815838250144130357873143650398091567710784700772342324535359362614734076528626918623067302698453414633537186728160201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5421040815838250144130357873143650398091567710784700772342324535359362614734076528626918623067302698453414633537186728160201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5421040815838250144130357873143650398091567710784700772342324535359362614734076528626918623067302698453414633537186728160201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13798266125828222423088268071423455991039216937943687800078992791871703533055452933121306668674404513295899208649 : Int) * 5421040815838250144130357873143650398091567710784700772342324535359362614734076528626918623067302698453414633537186728160201 = (13798266125828222423088268071423455991039216937943687800078992791871703533055452933121306668674404513295899208649 : Int) * 5421040815838250144130357873143650398091567710784700772342324535359362614734076528626918623067302698453414633537186728160201 := rfl
  have hBridge19 : (q11EdgeS003G020082P05LogP4 * (q11EdgeS003G020082P05LogY ^ 2)) = q11EdgeS003G020082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P05LogY ^ 2) 4 q11EdgeS003G020082P05LogP4 q11EdgeS003G020082P05LogP5 q11EdgeS003G020082P05LogP4_exact hBridge19
theorem q11EdgeS003G020082P05LogP6_exact : (q11EdgeS003G020082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P05LogP6 := by
  have hBridge1 : q11EdgeS003G020082P05LogP6 = N3.frac (369648901788457742022883784778686989711604355829264138415796698104683680530173919427446811279075218766082778435538473123975073694246321) (30262110490299787578757090402615856301394218734936583161392448417845272399186014852041150658402882369979517559261122057802047106410348246757050181041) := rfl
  have hBridge2 : q11EdgeS003G020082P05LogP5 = N3.frac (13798266125828222423088268071423455991039216937943687800078992791871703533055452933121306668674404513295899208649) (5421040815838250144130357873143650398091567710784700772342324535359362614734076528626918623067302698453414633537186728160201) := rfl
  have hBridge3 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hInt4 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163675038477 : Int) * (163675038477 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 2362698294029 * 2362698294029 := rfl
  have hBridge8 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P05LogY ^ 2) = (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) := pow_two q11EdgeS003G020082P05LogY
  have hBridge10 : (q11EdgeS003G020082P05LogY ^ 2) = N3.frac (26789518220447430479529) (5582343228607546937052841) := hBridge9.trans hBridge8
  have hInt11 : (5421040815838250144130357873143650398091567710784700772342324535359362614734076528626918623067302698453414633537186728160201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30262110490299787578757090402615856301394218734936583161392448417845272399186014852041150658402882369979517559261122057802047106410348246757050181041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13798266125828222423088268071423455991039216937943687800078992791871703533055452933121306668674404513295899208649 : Int) * (26789518220447430479529 : Int) * (30262110490299787578757090402615856301394218734936583161392448417845272399186014852041150658402882369979517559261122057802047106410348246757050181041 : Int) = (369648901788457742022883784778686989711604355829264138415796698104683680530173919427446811279075218766082778435538473123975073694246321 : Int) * 5421040815838250144130357873143650398091567710784700772342324535359362614734076528626918623067302698453414633537186728160201 * 5582343228607546937052841 := rfl
  have hBridge15 : (q11EdgeS003G020082P05LogP5 * (q11EdgeS003G020082P05LogY ^ 2)) = N3.frac (369648901788457742022883784778686989711604355829264138415796698104683680530173919427446811279075218766082778435538473123975073694246321) (30262110490299787578757090402615856301394218734936583161392448417845272399186014852041150658402882369979517559261122057802047106410348246757050181041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30262110490299787578757090402615856301394218734936583161392448417845272399186014852041150658402882369979517559261122057802047106410348246757050181041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30262110490299787578757090402615856301394218734936583161392448417845272399186014852041150658402882369979517559261122057802047106410348246757050181041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (369648901788457742022883784778686989711604355829264138415796698104683680530173919427446811279075218766082778435538473123975073694246321 : Int) * 30262110490299787578757090402615856301394218734936583161392448417845272399186014852041150658402882369979517559261122057802047106410348246757050181041 = (369648901788457742022883784778686989711604355829264138415796698104683680530173919427446811279075218766082778435538473123975073694246321 : Int) * 30262110490299787578757090402615856301394218734936583161392448417845272399186014852041150658402882369979517559261122057802047106410348246757050181041 := rfl
  have hBridge19 : (q11EdgeS003G020082P05LogP5 * (q11EdgeS003G020082P05LogY ^ 2)) = q11EdgeS003G020082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P05LogY ^ 2) 5 q11EdgeS003G020082P05LogP5 q11EdgeS003G020082P05LogP6 q11EdgeS003G020082P05LogP5_exact hBridge19
def q11EdgeS003G020082P05LogPositive : QI := ⟨((457352143361 : Rat) / 549755813888), ((228676071681 : Rat) / 274877906944)⟩
theorem q11EdgeS003G020082P05LogPositive_exact : logPos q11EdgeS003G020082P05LogArgument q11EdgeS003G020082P05LogK = q11EdgeS003G020082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082P05LogArgument q11EdgeS003G020082P05LogK q11EdgeS003G020082P05LogDown q11EdgeS003G020082P05LogUp q11EdgeS003G020082P05LogY q11EdgeS003G020082P05LogH0 q11EdgeS003G020082P05LogP6 q11EdgeS003G020082P05LogPositive
    q11EdgeS003G020082P05LogDown_exact q11EdgeS003G020082P05LogUp_exact q11EdgeS003G020082P05LogY_exact q11EdgeS003G020082P05LogH0_exact q11EdgeS003G020082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P05LogDown = N3.frac (1263186666253) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082P05LogUp = N3.frac (631593333127) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G020082P05LogY = N3.frac (163675038477) (2362698294029) := rfl
  have hBridge7 : q11EdgeS003G020082P05LogH0 = N3.frac (2090449007552382249872490574452964287470763122385993195832418011175006192688223596036891849632130291888588277711787423430076012) (2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385) := rfl
  have hBridge8 : q11EdgeS003G020082P05LogP6 = N3.frac (369648901788457742022883784778686989711604355829264138415796698104683680530173919427446811279075218766082778435538473123975073694246321) (30262110490299787578757090402615856301394218734936583161392448417845272399186014852041150658402882369979517559261122057802047106410348246757050181041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1263186666253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263186666252 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2362698294029 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2362698294028 rfl
  have hInt15 : (0 : Int) * 2362698294029 ≤ (163675038477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163675038477 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G020082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4931189296665405611969423567146314362467445492826444051194682821143046913239726306566627139823328422561275923984416687634108924457789834165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (163675038477 : Int) * (2090449007552382249872490574452964287470763122385993195832418011175006192688223596036891849632130291888588277711787423430076012 : Int) * (4931189296665405611969423567146314362467445492826444051194682821143046913239726306566627139823328422561275923984416687634108924457789834165 : Int) = (342154321745342628340891723117408762978484043069080096373731214023016954568958273146117578200026623820341927351687968046362382583134713724 : Int) * 2362698294029 * 2087100714097726305490187781160305403265253568652109797351794946113354606672619463521363669880911538904564633911816890341677385 := rfl
  have hBridge21 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogH0) = N3.frac (342154321745342628340891723117408762978484043069080096373731214023016954568958273146117578200026623820341927351687968046362382583134713724) (4931189296665405611969423567146314362467445492826444051194682821143046913239726306566627139823328422561275923984416687634108924457789834165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4931189296665405611969423567146314362467445492826444051194682821143046913239726306566627139823328422561275923984416687634108924457789834165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4931189296665405611969423567146314362467445492826444051194682821143046913239726306566627139823328422561275923984416687634108924457789834165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (342154321745342628340891723117408762978484043069080096373731214023016954568958273146117578200026623820341927351687968046362382583134713724 : Int) * (4931189296665405611969423567146314362467445492826444051194682821143046913239726306566627139823328422561275923984416687634108924457789834165 : Int) = (684308643490685256681783446234817525956968086138160192747462428046033909137916546292235156400053247640683854703375936092724765166269427448 : Int) * 1 * 4931189296665405611969423567146314362467445492826444051194682821143046913239726306566627139823328422561275923984416687634108924457789834165 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogH0)) = N3.frac (684308643490685256681783446234817525956968086138160192747462428046033909137916546292235156400053247640683854703375936092724765166269427448) (4931189296665405611969423567146314362467445492826444051194682821143046913239726306566627139823328422561275923984416687634108924457789834165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30262110490299787578757090402615856301394218734936583161392448417845272399186014852041150658402882369979517559261122057802047106410348246757050181041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (71500236829148412865110461974448212442329130259237935576924225453006405257639597179152683509114660309326966540938702995713238627699625632644673594373916299304189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (163675038477 : Int) * (369648901788457742022883784778686989711604355829264138415796698104683680530173919427446811279075218766082778435538473123975073694246321 : Int) * (71500236829148412865110461974448212442329130259237935576924225453006405257639597179152683509114660309326966540938702995713238627699625632644673594373916299304189 : Int) = (60502298223206615040084043288150979970586146073755607097801778386893654384690192021789254645973594016515791223003825452780450578094677123190693117 : Int) * 2362698294029 * 30262110490299787578757090402615856301394218734936583161392448417845272399186014852041150658402882369979517559261122057802047106410348246757050181041 := rfl
  have hBridge31 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogP6) = N3.frac (60502298223206615040084043288150979970586146073755607097801778386893654384690192021789254645973594016515791223003825452780450578094677123190693117) (71500236829148412865110461974448212442329130259237935576924225453006405257639597179152683509114660309326966540938702995713238627699625632644673594373916299304189) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2362698294029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (163675038477 : Int) * (163675038477 : Int) * (5582343228607546937052841 : Int) = (26789518220447430479529 : Int) * 2362698294029 * 2362698294029 := rfl
  have hBridge36 : (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) = N3.frac (26789518220447430479529) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G020082P05LogY ^ 2) = (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogY) := pow_two q11EdgeS003G020082P05LogY
  have hBridge38 : (q11EdgeS003G020082P05LogY ^ 2) = N3.frac (26789518220447430479529) (5582343228607546937052841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5582343228607546937052841 - (26789518220447430479529 : Int) * 1) * (5582343228607546937052841 : Int) = (5555553710387099506573312 : Int) * 1 * 5582343228607546937052841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G020082P05LogY ^ 2)) = N3.frac (5555553710387099506573312) (5582343228607546937052841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (71500236829148412865110461974448212442329130259237935576924225453006405257639597179152683509114660309326966540938702995713238627699625632644673594373916299304189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5582343228607546937052841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (71157109074573105765689162240919401146464446351829533781433842144446585561877130947625735567799015201794477039638767118626224498255215129933346806508669682843648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5555553710387099506573312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (60502298223206615040084043288150979970586146073755607097801778386893654384690192021789254645973594016515791223003825452780450578094677123190693117 : Int) * 5582343228607546937052841 * (71157109074573105765689162240919401146464446351829533781433842144446585561877130947625735567799015201794477039638767118626224498255215129933346806508669682843648 : Int) = (60502298223206615040084043288150979970586146073755607097801778386893654384690192021789254645973594016515791223003825452780450578094677123190693117 : Int) * 71500236829148412865110461974448212442329130259237935576924225453006405257639597179152683509114660309326966540938702995713238627699625632644673594373916299304189 * (5555553710387099506573312 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogP6) / ((1 : Rat) - (q11EdgeS003G020082P05LogY ^ 2))) = N3.frac (60502298223206615040084043288150979970586146073755607097801778386893654384690192021789254645973594016515791223003825452780450578094677123190693117) (71157109074573105765689162240919401146464446351829533781433842144446585561877130947625735567799015201794477039638767118626224498255215129933346806508669682843648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (71157109074573105765689162240919401146464446351829533781433842144446585561877130947625735567799015201794477039638767118626224498255215129933346806508669682843648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35578554537286552882844581120459700573232223175914766890716921072223292780938565473812867783899507600897238519819383559313112249127607564966673403254334841421824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (60502298223206615040084043288150979970586146073755607097801778386893654384690192021789254645973594016515791223003825452780450578094677123190693117 : Int) * (35578554537286552882844581120459700573232223175914766890716921072223292780938565473812867783899507600897238519819383559313112249127607564966673403254334841421824 : Int) = (60502298223206615040084043288150979970586146073755607097801778386893654384690192021789254645973594016515791223003825452780450578094677123190693117 : Int) * 1 * 71157109074573105765689162240919401146464446351829533781433842144446585561877130947625735567799015201794477039638767118626224498255215129933346806508669682843648 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogP6) / ((1 : Rat) - (q11EdgeS003G020082P05LogY ^ 2)))) = N3.frac (60502298223206615040084043288150979970586146073755607097801778386893654384690192021789254645973594016515791223003825452780450578094677123190693117) (35578554537286552882844581120459700573232223175914766890716921072223292780938565473812867783899507600897238519819383559313112249127607564966673403254334841421824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G020082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G020082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G020082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G020082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((631593333127 : Int) * 1099511627776 - (1263186666253 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G020082P05LogUp - q11EdgeS003G020082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1263186666253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1263186666253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1263186666253 : Int) = (1 : Int) * 1099511627776 * (1263186666253 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G020082P05LogUp - q11EdgeS003G020082P05LogDown) / q11EdgeS003G020082P05LogDown) = N3.frac (1) (1263186666253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4931189296665405611969423567146314362467445492826444051194682821143046913239726306566627139823328422561275923984416687634108924457789834165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (35578554537286552882844581120459700573232223175914766890716921072223292780938565473812867783899507600897238519819383559313112249127607564966673403254334841421824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((684308643490685256681783446234817525956968086138160192747462428046033909137916546292235156400053247640683854703375936092724765166269427448 : Int) * 35578554537286552882844581120459700573232223175914766890716921072223292780938565473812867783899507600897238519819383559313112249127607564966673403254334841421824 - (60502298223206615040084043288150979970586146073755607097801778386893654384690192021789254645973594016515791223003825452780450578094677123190693117 : Int) * 4931189296665405611969423567146314362467445492826444051194682821143046913239726306566627139823328422561275923984416687634108924457789834165) * (13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240 : Int) = (1900856711697296389835124590266389244952572765233869154451645869580367406201105356672400864668758429033929904394240063647323301842115717517194111486821520921683843 : Int) * 4931189296665405611969423567146314362467445492826444051194682821143046913239726306566627139823328422561275923984416687634108924457789834165 * 35578554537286552882844581120459700573232223175914766890716921072223292780938565473812867783899507600897238519819383559313112249127607564966673403254334841421824 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogP6) / ((1 : Rat) - (q11EdgeS003G020082P05LogY ^ 2))))) = N3.frac (1900856711697296389835124590266389244952572765233869154451645869580367406201105356672400864668758429033929904394240063647323301842115717517194111486821520921683843) (13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G020082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1306318616567165647496715901506136390752258865616529965679742299347492954317221422902865800552493136057418520939871089013628789512074366809098173165599719424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1900856711697296389835124590266389244952572765233869154451645869580367406201105356672400864668758429033929904394240063647323301842115717517194111486821520921683843 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240) * (1306318616567165647496715901506136390752258865616529965679742299347492954317221422902865800552493136057418520939871089013628789512074366809098173165599719424000000000000000000000 : Int) = (1086750888497914268381342482717137767482066140484736058173882559396052596657261591052861537374344221518934219905698119169150141704123679004271525128600186548536782734811109937683 : Int) * 13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogP6) / ((1 : Rat) - (q11EdgeS003G020082P05LogY ^ 2))))) + ((q11EdgeS003G020082P05LogK : Rat) * L2.lo)) = N3.frac (1086750888497914268381342482717137767482066140484736058173882559396052596657261591052861537374344221518934219905698119169150141704123679004271525128600186548536782734811109937683) (1306318616567165647496715901506136390752258865616529965679742299347492954317221422902865800552493136057418520939871089013628789512074366809098173165599719424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4931189296665405611969423567146314362467445492826444051194682821143046913239726306566627139823328422561275923984416687634108924457789834165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (35578554537286552882844581120459700573232223175914766890716921072223292780938565473812867783899507600897238519819383559313112249127607564966673403254334841421824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((684308643490685256681783446234817525956968086138160192747462428046033909137916546292235156400053247640683854703375936092724765166269427448 : Int) * 35578554537286552882844581120459700573232223175914766890716921072223292780938565473812867783899507600897238519819383559313112249127607564966673403254334841421824 + (60502298223206615040084043288150979970586146073755607097801778386893654384690192021789254645973594016515791223003825452780450578094677123190693117 : Int) * 4931189296665405611969423567146314362467445492826444051194682821143046913239726306566627139823328422561275923984416687634108924457789834165) * (13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240 : Int) = (1900856711697342976604756459359970109665904641488446505784122661397832713570463264786277076116615206760007304061632780806565014787714358464139244388206377755383933 : Int) * 4931189296665405611969423567146314362467445492826444051194682821143046913239726306566627139823328422561275923984416687634108924457789834165 * 35578554537286552882844581120459700573232223175914766890716921072223292780938565473812867783899507600897238519819383559313112249127607564966673403254334841421824 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogP6) / ((1 : Rat) - (q11EdgeS003G020082P05LogY ^ 2))))) = N3.frac (1900856711697342976604756459359970109665904641488446505784122661397832713570463264786277076116615206760007304061632780806565014787714358464139244388206377755383933) (13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1263186666253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1900856711697342976604756459359970109665904641488446505784122661397832713570463264786277076116615206760007304061632780806565014787714358464139244388206377755383933 : Int) * 1263186666253 + (1 : Int) * 13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240) * (13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240 : Int) = (1900856711708186776545652796746457682336811562568117683131374977457406428742765295547318163550698807968617718035529970515132183651471232931798990625738506250918013 : Int) * 13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240 * 1263186666253 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogP6) / ((1 : Rat) - (q11EdgeS003G020082P05LogY ^ 2))))) + ((q11EdgeS003G020082P05LogUp - q11EdgeS003G020082P05LogDown) / q11EdgeS003G020082P05LogDown)) = N3.frac (1900856711708186776545652796746457682336811562568117683131374977457406428742765295547318163550698807968617718035529970515132183651471232931798990625738506250918013) (13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G020082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1306318616567165647496715901506136390752258865616529965679742299347492954317221422902865800552493136057418520939871089013628789512074366809098173165599719424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1900856711708186776545652796746457682336811562568117683131374977457406428742765295547318163550698807968617718035529970515132183651471232931798990625738506250918013 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240) * (1306318616567165647496715901506136390752258865616529965679742299347492954317221422902865800552493136057418520939871089013628789512074366809098173165599719424000000000000000000000 : Int) = (1086750888498952856592805071025178744983375913077817104602603368741275661823218656014077821802235163772247834535261566863371096469394482273175298184137516626828326624834619813357 : Int) * 13697743496855322859895163731376984720694405922727185252926014612805967720661347707417954096801310426345436830130462670335548215914128912512169260252918913947402240 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogP6) / ((1 : Rat) - (q11EdgeS003G020082P05LogY ^ 2))))) + ((q11EdgeS003G020082P05LogUp - q11EdgeS003G020082P05LogDown) / q11EdgeS003G020082P05LogDown)) + ((q11EdgeS003G020082P05LogK : Rat) * L2.hi)) = N3.frac (1086750888498952856592805071025178744983375913077817104602603368741275661823218656014077821802235163772247834535261566863371096469394482273175298184137516626828326624834619813357) (1306318616567165647496715901506136390752258865616529965679742299347492954317221422902865800552493136057418520939871089013628789512074366809098173165599719424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1306318616567165647496715901506136390752258865616529965679742299347492954317221422902865800552493136057418520939871089013628789512074366809098173165599719424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (914704286722 : Int) * 1306318616567165647496715901506136390752258865616529965679742299347492954317221422902865800552493136057418520939871089013628789512074366809098173165599719424000000000000000000000 ≤ (1086750888497914268381342482717137767482066140484736058173882559396052596657261591052861537374344221518934219905698119169150141704123679004271525128600186548536782734811109937683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616927010161198355815601286760720327997143974659623121990045221882716191871649837151328526620983900245874698493208540115830774876363825720146701185688527634216427471125251883008 rfl
  have hInt114 : (1086750888497914268381342482717137767482066140484736058173882559396052596657261591052861537374344221518934219905698119169150141704123679004271525128600186548536782734811109937683 : Int) * 1099511627776 < ((914704286722 : Int)+1) * 1306318616567165647496715901506136390752258865616529965679742299347492954317221422902865800552493136057418520939871089013628789512074366809098173165599719424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 689391606405967291681114614745416062755114890956906843689697077464776762445571585751537273931509235811543822446662548897798014635710541088951471979911191789783572528874748116991 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogP6) / ((1 : Rat) - (q11EdgeS003G020082P05LogY ^ 2))))) + ((q11EdgeS003G020082P05LogK : Rat) * L2.lo))) = N3.frac (914704286722) 1099511627776 := root129_rdn_cert (914704286722 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1306318616567165647496715901506136390752258865616529965679742299347492954317221422902865800552493136057418520939871089013628789512074366809098173165599719424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((914704286724 : Int)-1) * 1306318616567165647496715901506136390752258865616529965679742299347492954317221422902865800552493136057418520939871089013628789512074366809098173165599719424000000000000000000000 < (1086750888498952856592805071025178744983375913077817104602603368741275661823218656014077821802235163772247834535261566863371096469394482273175298184137516626828326624834619813357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452548208568227680619166267429885173079818942979341796920668032976799313988719614357433537615760515362129804096853333273966881003738814312987572735429751826112897782256377004031 rfl
  have hInt118 : (1086750888498952856592805071025178744983375913077817104602603368741275661823218656014077821802235163772247834535261566863371096469394482273175298184137516626828326624834619813357 : Int) * 1099511627776 ≤ (914704286724 : Int) * 1306318616567165647496715901506136390752258865616529965679742299347492954317221422902865800552493136057418520939871089013628789512074366809098173165599719424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 853770407998937966877549634076251217672439922637188168759074266370693640328501808545432262936732620695288716843017755739661908508335552496110600430169967597887102217743622995968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogP6) / ((1 : Rat) - (q11EdgeS003G020082P05LogY ^ 2))))) + ((q11EdgeS003G020082P05LogUp - q11EdgeS003G020082P05LogDown) / q11EdgeS003G020082P05LogDown)) + ((q11EdgeS003G020082P05LogK : Rat) * L2.hi))) = N3.frac (914704286724) 1099511627776 := root129_rup_cert (914704286724 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G020082P05LogPositive.lo = N3.frac (457352143361) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G020082P05LogPositive.hi = N3.frac (228676071681) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (914704286722 : Int) * 549755813888 = (457352143361 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogP6) / ((1 : Rat) - (q11EdgeS003G020082P05LogY ^ 2))))) + ((q11EdgeS003G020082P05LogK : Rat) * L2.lo))) = q11EdgeS003G020082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (914704286724 : Int) * 274877906944 = (228676071681 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P05LogY * q11EdgeS003G020082P05LogP6) / ((1 : Rat) - (q11EdgeS003G020082P05LogY ^ 2))))) + ((q11EdgeS003G020082P05LogUp - q11EdgeS003G020082P05LogDown) / q11EdgeS003G020082P05LogDown)) + ((q11EdgeS003G020082P05LogK : Rat) * L2.hi))) = q11EdgeS003G020082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G020082P05LogValue : QI := ⟨((457352143361 : Rat) / 549755813888), ((228676071681 : Rat) / 274877906944)⟩
theorem q11EdgeS003G020082P05LogValue_exact : logI q11EdgeS003G020082P05LogArgument = q11EdgeS003G020082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082P05LogArgument q11EdgeS003G020082P05LogK q11EdgeS003G020082P05LogPositive q11EdgeS003G020082P05LogValue q11EdgeS003G020082P05LogK_exact q11EdgeS003G020082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P05LogArgument = N3.frac (931746580093497280634868891250500906012809) (405508633966152954889258393564596006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (405508633966152954889258393564596006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405508633966152954889258393564596006249999 rfl
  have hInt7 : (0 : Int) * 405508633966152954889258393564596006250000 < (931746580093497280634868891250500906012809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 931746580093497280634868891250500906012808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P05LogPositive.lo = N3.frac (457352143361) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G020082P05LogPositive.hi = N3.frac (228676071681) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G020082P05LogValue.lo = N3.frac (457352143361) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G020082P05LogValue.hi = N3.frac (228676071681) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (457352143361 : Int) * 549755813888 = (457352143361 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G020082P05LogPositive.lo = q11EdgeS003G020082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (228676071681 : Int) * 274877906944 = (228676071681 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G020082P05LogPositive.hi = q11EdgeS003G020082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082P05AtanMagnitude : Rat := ((945032152661560571197 : Rat) / 196623524862500000000)
def q11EdgeS003G020082P05AtanReduced : Rat := ((196623524862500000000 : Rat) / 945032152661560571197)
def q11EdgeS003G020082P05AtanRatio : Rat := ((-158538053211560571197 : Rat) / 3976752135508742284788)
def q11EdgeS003G020082P05AtanDown : Rat := ((-21916683139 : Rat) / 549755813888)
def q11EdgeS003G020082P05AtanUp : Rat := ((-43833366277 : Rat) / 1099511627776)
def q11EdgeS003G020082P05AtanIndex : Nat := 1
theorem q11EdgeS003G020082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082P05AtanArgument = q11EdgeS003G020082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082P05AtanArgument = N3.frac (945032152661560571197) (196623524862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (196623524862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196623524862499999999 rfl
  have hInt5 : (0 : Int) * 196623524862500000000 ≤ (945032152661560571197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 945032152661560571197 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082P05AtanMagnitude = N3.frac (945032152661560571197) (196623524862500000000) := rfl
  have hInt8 : (196623524862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (196623524862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (945032152661560571197 : Int) * 196623524862500000000 = (945032152661560571197 : Int) * 196623524862500000000 := rfl
  have hBridge11 : q11EdgeS003G020082P05AtanArgument = q11EdgeS003G020082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082P05AtanMagnitude = q11EdgeS003G020082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G020082P05AtanMagnitude = N3.frac (945032152661560571197) (196623524862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (196623524862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196623524862499999999 rfl
  have hInt5 : (1 : Int) * 196623524862500000000 < (945032152661560571197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748408627799060571196 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (196623524862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (945032152661560571197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (945032152661560571197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 196623524862500000000 * (945032152661560571197 : Int) = (196623524862500000000 : Int) * 1 * (945032152661560571197 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082P05AtanMagnitude) = N3.frac (196623524862500000000) (945032152661560571197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082P05AtanReduced = N3.frac (196623524862500000000) (945032152661560571197) := rfl
  have hInt14 : (945032152661560571197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (945032152661560571197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (196623524862500000000 : Int) * 945032152661560571197 = (196623524862500000000 : Int) * 945032152661560571197 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082P05AtanMagnitude) = q11EdgeS003G020082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082P05AtanIndex_exact : atIdx q11EdgeS003G020082P05AtanReduced = q11EdgeS003G020082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G020082P05AtanReduced = N3.frac (196623524862500000000) (945032152661560571197) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (945032152661560571197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945032152661560571196 rfl
  have hInt12 : (1 : Int) * 945032152661560571197 ≤ (196623524862500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 627956046238439428803 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G020082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (945032152661560571197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945032152661560571196 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (196623524862500000000 : Int) * 8 < (3 : Int) * 945032152661560571197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1262108259084681713590 rfl
  have hBridge25 : q11EdgeS003G020082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G020082P05AtanIndex]
theorem q11EdgeS003G020082P05AtanRatio_exact : (q11EdgeS003G020082P05AtanReduced - (q11EdgeS003G020082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082P05AtanReduced * ((q11EdgeS003G020082P05AtanIndex : Rat) / 4)) = q11EdgeS003G020082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G020082P05AtanReduced = N3.frac (196623524862500000000) (945032152661560571197) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G020082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G020082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G020082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (945032152661560571197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3780128610646242284788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((196623524862500000000 : Int) * 4 - (1 : Int) * 945032152661560571197) * (3780128610646242284788 : Int) = (-158538053211560571197 : Int) * 945032152661560571197 * 4 := rfl
  have hBridge16 : (q11EdgeS003G020082P05AtanReduced - ((q11EdgeS003G020082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-158538053211560571197) (3780128610646242284788) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (945032152661560571197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (945032152661560571197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (196623524862500000000 : Int) * (1 : Int) * (945032152661560571197 : Int) = (49155881215625000000 : Int) * 945032152661560571197 * 4 := rfl
  have hBridge22 : (q11EdgeS003G020082P05AtanReduced * ((q11EdgeS003G020082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (49155881215625000000) (945032152661560571197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (945032152661560571197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (945032152661560571197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 945032152661560571197 + (49155881215625000000 : Int) * 1) * (945032152661560571197 : Int) = (994188033877185571197 : Int) * 1 * 945032152661560571197 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082P05AtanReduced * ((q11EdgeS003G020082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (994188033877185571197) (945032152661560571197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3780128610646242284788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (945032152661560571197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3976752135508742284788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (994188033877185571197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-158538053211560571197 : Int) * 945032152661560571197 * (3976752135508742284788 : Int) = (-158538053211560571197 : Int) * 3780128610646242284788 * (994188033877185571197 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082P05AtanReduced - ((q11EdgeS003G020082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P05AtanReduced * ((q11EdgeS003G020082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-158538053211560571197) (3976752135508742284788) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082P05AtanRatio = N3.frac (-158538053211560571197) (3976752135508742284788) := rfl
  have hInt35 : (3976752135508742284788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3976752135508742284788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-158538053211560571197 : Int) * 3976752135508742284788 = (-158538053211560571197 : Int) * 3976752135508742284788 := rfl
  have hBridge38 : ((q11EdgeS003G020082P05AtanReduced - ((q11EdgeS003G020082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P05AtanReduced * ((q11EdgeS003G020082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082P05AtanDown_exact : rdn q11EdgeS003G020082P05AtanRatio = q11EdgeS003G020082P05AtanDown := by
  have hBridge1 : q11EdgeS003G020082P05AtanRatio = N3.frac (-158538053211560571197) (3976752135508742284788) := rfl
  have hInt2 : 0 < (3976752135508742284788 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-43833366278 : Int) * 3976752135508742284788 ≤ (-158538053211560571197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1492322302185180811192 rfl
  have hInt4 : (-158538053211560571197 : Int) * 1099511627776 < ((-43833366278 : Int)+1) * 3976752135508742284788 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2484429833323561473595 rfl
  have hBridge5 : (rdn q11EdgeS003G020082P05AtanRatio) = N3.frac (-43833366278) 1099511627776 := root129_rdn_cert (-43833366278 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-43833366278 : Int) * 549755813888 = (-21916683139 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082P05AtanRatio) = q11EdgeS003G020082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082P05AtanUp_exact : rup q11EdgeS003G020082P05AtanRatio = q11EdgeS003G020082P05AtanUp := by
  have hBridge1 : q11EdgeS003G020082P05AtanRatio = N3.frac (-158538053211560571197) (3976752135508742284788) := rfl
  have hInt2 : 0 < (3976752135508742284788 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-43833366277 : Int)-1) * 3976752135508742284788 < (-158538053211560571197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1492322302185180811191 rfl
  have hInt4 : (-158538053211560571197 : Int) * 1099511627776 ≤ (-43833366277 : Int) * 3976752135508742284788 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2484429833323561473596 rfl
  have hBridge5 : (rup q11EdgeS003G020082P05AtanRatio) = N3.frac (-43833366277) 1099511627776 := root129_rup_cert (-43833366277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P05AtanUp = N3.frac (-43833366277) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-43833366277 : Int) * 1099511627776 = (-43833366277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082P05AtanRatio) = q11EdgeS003G020082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082P05AtanH0 : Rat := ((8733164270172135956245881312400613747811072528250161539179089427253336172645224627147428388815657729313750231386760350477 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G020082P05AtanH1 : Rat := ((9627793467727611008153917026980150895688005595672287736409041506065353064648955246071045285463323 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G020082P05AtanH2 : Rat := ((19109948967944900177446534657403071550774692777870799712961850065210309117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G020082P05AtanH3 : Rat := ((9031877506555703433189214553289931636791757257199 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G020082P05AtanH4 : Rat := ((3320222934941892288402095 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G020082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P05AtanP1 : Rat := ((480340999815326893321 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G020082P05AtanP2 : Rat := ((230727476103587870563509078330473314409041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G020082P05AtanP3 : Rat := ((110827866556464341526092208119112526449444697372576463564915161 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G020082P05AtanP4 : Rat := ((53235168229131711849396741620435114055281177844837241387038229084892865831062539681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G020082P05AtanP5 : Rat := ((25571033932518251699998128128795890273362203102838492105610930808805939258512750614005374617570016370601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G020082P05AtanP6 : Rat := ((12282816005457467262516528880205619309767639904351147530884302455305666909650166169385836296156261935240988480040225127655921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G020082P05AtanH6_exact : hsum (-q11EdgeS003G020082P05AtanDown ^ 2) 6 0 = q11EdgeS003G020082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21916683139 : Int) * (-21916683139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (480340999815326893321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05AtanDown ^ 2) = (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) := pow_two q11EdgeS003G020082P05AtanDown
  have hBridge8 : (q11EdgeS003G020082P05AtanDown ^ 2) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P05AtanDown ^ 2)) = N3.frac (-480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082P05AtanH5_exact : hsum (-q11EdgeS003G020082P05AtanDown ^ 2) 5 1 = q11EdgeS003G020082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21916683139 : Int) * (-21916683139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (480340999815326893321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05AtanDown ^ 2) = (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) := pow_two q11EdgeS003G020082P05AtanDown
  have hBridge8 : (q11EdgeS003G020082P05AtanDown ^ 2) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P05AtanDown ^ 2)) = N3.frac (-480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-480340999815326893321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH6)) = q11EdgeS003G020082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P05AtanDown ^ 2) 5 0 q11EdgeS003G020082P05AtanH6 q11EdgeS003G020082P05AtanH5 q11EdgeS003G020082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c0a16672f138f215 : q11EdgeS003G020082P05AtanH4 = N3.frac (3320222934941892288402095) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P05AtanH4_exact : hsum (-q11EdgeS003G020082P05AtanDown ^ 2) 4 2 = q11EdgeS003G020082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21916683139 : Int) * (-21916683139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (480340999815326893321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05AtanDown ^ 2) = (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) := pow_two q11EdgeS003G020082P05AtanDown
  have hBridge8 : (q11EdgeS003G020082P05AtanDown ^ 2) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P05AtanDown ^ 2)) = N3.frac (-480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P05AtanH4 = N3.frac (3320222934941892288402095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c0a16672f138f215
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-480340999815326893321 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-480340999815326893321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH5) = N3.frac (-480340999815326893321) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-480340999815326893321 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320222934941892288402095 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH5)) = N3.frac (3320222934941892288402095) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320222934941892288402095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320222934941892288402095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH5)) = q11EdgeS003G020082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P05AtanDown ^ 2) 4 1 q11EdgeS003G020082P05AtanH5 q11EdgeS003G020082P05AtanH4 q11EdgeS003G020082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8457c75860287764 : q11EdgeS003G020082P05AtanH3 = N3.frac (9031877506555703433189214553289931636791757257199) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P05AtanH3_exact : hsum (-q11EdgeS003G020082P05AtanDown ^ 2) 3 3 = q11EdgeS003G020082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21916683139 : Int) * (-21916683139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (480340999815326893321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05AtanDown ^ 2) = (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) := pow_two q11EdgeS003G020082P05AtanDown
  have hBridge8 : (q11EdgeS003G020082P05AtanDown ^ 2) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P05AtanDown ^ 2)) = N3.frac (-480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P05AtanH3 = N3.frac (9031877506555703433189214553289931636791757257199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8457c75860287764
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P05AtanH4 = N3.frac (3320222934941892288402095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c0a16672f138f215
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-480340999815326893321 : Int) * (3320222934941892288402095 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1594839204179767599440764163152792475617907495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH4) = N3.frac (-1594839204179767599440764163152792475617907495) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1594839204179767599440764163152792475617907495 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9031877506555703433189214553289931636791757257199 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH4)) = N3.frac (9031877506555703433189214553289931636791757257199) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9031877506555703433189214553289931636791757257199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9031877506555703433189214553289931636791757257199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH4)) = q11EdgeS003G020082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P05AtanDown ^ 2) 3 2 q11EdgeS003G020082P05AtanH4 q11EdgeS003G020082P05AtanH3 q11EdgeS003G020082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_067ea5f405927d24 : q11EdgeS003G020082P05AtanH2 = N3.frac (19109948967944900177446534657403071550774692777870799712961850065210309117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P05AtanH2_exact : hsum (-q11EdgeS003G020082P05AtanDown ^ 2) 2 4 = q11EdgeS003G020082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21916683139 : Int) * (-21916683139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (480340999815326893321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05AtanDown ^ 2) = (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) := pow_two q11EdgeS003G020082P05AtanDown
  have hBridge8 : (q11EdgeS003G020082P05AtanDown ^ 2) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P05AtanDown ^ 2)) = N3.frac (-480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P05AtanH2 = N3.frac (19109948967944900177446534657403071550774692777870799712961850065210309117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_067ea5f405927d24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P05AtanH3 = N3.frac (9031877506555703433189214553289931636791757257199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8457c75860287764
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-480340999815326893321 : Int) * (9031877506555703433189214553289931636791757257199 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4338381071708528264521718565768600683956258597102363589733416632267879 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH3) = N3.frac (-4338381071708528264521718565768600683956258597102363589733416632267879) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4338381071708528264521718565768600683956258597102363589733416632267879 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19109948967944900177446534657403071550774692777870799712961850065210309117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH3)) = N3.frac (19109948967944900177446534657403071550774692777870799712961850065210309117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19109948967944900177446534657403071550774692777870799712961850065210309117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19109948967944900177446534657403071550774692777870799712961850065210309117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH3)) = q11EdgeS003G020082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P05AtanDown ^ 2) 2 3 q11EdgeS003G020082P05AtanH3 q11EdgeS003G020082P05AtanH2 q11EdgeS003G020082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5495e176afe4c929 : q11EdgeS003G020082P05AtanH1 = N3.frac (9627793467727611008153917026980150895688005595672287736409041506065353064648955246071045285463323) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P05AtanH1_exact : hsum (-q11EdgeS003G020082P05AtanDown ^ 2) 1 5 = q11EdgeS003G020082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21916683139 : Int) * (-21916683139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (480340999815326893321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05AtanDown ^ 2) = (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) := pow_two q11EdgeS003G020082P05AtanDown
  have hBridge8 : (q11EdgeS003G020082P05AtanDown ^ 2) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P05AtanDown ^ 2)) = N3.frac (-480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P05AtanH1 = N3.frac (9627793467727611008153917026980150895688005595672287736409041506065353064648955246071045285463323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5495e176afe4c929
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P05AtanH2 = N3.frac (19109948967944900177446534657403071550774692777870799712961850065210309117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_067ea5f405927d24
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-480340999815326893321 : Int) * (19109948967944900177446534657403071550774692777870799712961850065210309117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-9179291993682527651747311402008058867165198554016753000462622976302338775419110477865692707557 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH2) = N3.frac (-9179291993682527651747311402008058867165198554016753000462622976302338775419110477865692707557) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-9179291993682527651747311402008058867165198554016753000462622976302338775419110477865692707557 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9627793467727611008153917026980150895688005595672287736409041506065353064648955246071045285463323 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH2)) = N3.frac (9627793467727611008153917026980150895688005595672287736409041506065353064648955246071045285463323) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9627793467727611008153917026980150895688005595672287736409041506065353064648955246071045285463323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9627793467727611008153917026980150895688005595672287736409041506065353064648955246071045285463323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH2)) = q11EdgeS003G020082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P05AtanDown ^ 2) 1 4 q11EdgeS003G020082P05AtanH2 q11EdgeS003G020082P05AtanH1 q11EdgeS003G020082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7634a070f1706159 : q11EdgeS003G020082P05AtanH0 = N3.frac (8733164270172135956245881312400613747811072528250161539179089427253336172645224627147428388815657729313750231386760350477) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P05AtanH0_exact : hsum (-q11EdgeS003G020082P05AtanDown ^ 2) 0 6 = q11EdgeS003G020082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21916683139 : Int) * (-21916683139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (480340999815326893321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P05AtanDown ^ 2) = (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) := pow_two q11EdgeS003G020082P05AtanDown
  have hBridge8 : (q11EdgeS003G020082P05AtanDown ^ 2) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P05AtanDown ^ 2)) = N3.frac (-480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P05AtanH0 = N3.frac (8733164270172135956245881312400613747811072528250161539179089427253336172645224627147428388815657729313750231386760350477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7634a070f1706159
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P05AtanH1 = N3.frac (9627793467727611008153917026980150895688005595672287736409041506065353064648955246071045285463323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5495e176afe4c929
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-480340999815326893321 : Int) * (9627793467727611008153917026980150895688005595672287736409041506065353064648955246071045285463323 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4624623940303753869118620207234049603410452368255913905124118072195087401996798039799295867621163191527591743679165683 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH1) = N3.frac (-4624623940303753869118620207234049603410452368255913905124118072195087401996798039799295867621163191527591743679165683) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4624623940303753869118620207234049603410452368255913905124118072195087401996798039799295867621163191527591743679165683 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733164270172135956245881312400613747811072528250161539179089427253336172645224627147428388815657729313750231386760350477 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH1)) = N3.frac (8733164270172135956245881312400613747811072528250161539179089427253336172645224627147428388815657729313750231386760350477) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733164270172135956245881312400613747811072528250161539179089427253336172645224627147428388815657729313750231386760350477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733164270172135956245881312400613747811072528250161539179089427253336172645224627147428388815657729313750231386760350477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P05AtanDown ^ 2)) * q11EdgeS003G020082P05AtanH1)) = q11EdgeS003G020082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P05AtanDown ^ 2) 0 5 q11EdgeS003G020082P05AtanH1 q11EdgeS003G020082P05AtanH0 q11EdgeS003G020082P05AtanH1_exact hBridge33
theorem q11EdgeS003G020082P05AtanP0_exact : (q11EdgeS003G020082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G020082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1e412406d3e89d34 : q11EdgeS003G020082P05AtanP1 = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P05AtanP1_exact : (q11EdgeS003G020082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G020082P05AtanP1 = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1e412406d3e89d34
  have hBridge2 : q11EdgeS003G020082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21916683139 : Int) * (-21916683139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (480340999815326893321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P05AtanDown ^ 2) = (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) := pow_two q11EdgeS003G020082P05AtanDown
  have hBridge10 : (q11EdgeS003G020082P05AtanDown ^ 2) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (480340999815326893321 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (480340999815326893321 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P05AtanP0 * (q11EdgeS003G020082P05AtanDown ^ 2)) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (480340999815326893321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (480340999815326893321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P05AtanP0 * (q11EdgeS003G020082P05AtanDown ^ 2)) = q11EdgeS003G020082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P05AtanDown ^ 2) 0 q11EdgeS003G020082P05AtanP0 q11EdgeS003G020082P05AtanP1 q11EdgeS003G020082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f09b75fcd11de3f5 : q11EdgeS003G020082P05AtanP2 = N3.frac (230727476103587870563509078330473314409041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P05AtanP2_exact : (q11EdgeS003G020082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G020082P05AtanP2 = N3.frac (230727476103587870563509078330473314409041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f09b75fcd11de3f5
  have hBridge2 : q11EdgeS003G020082P05AtanP1 = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1e412406d3e89d34
  have hBridge3 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21916683139 : Int) * (-21916683139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (480340999815326893321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P05AtanDown ^ 2) = (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) := pow_two q11EdgeS003G020082P05AtanDown
  have hBridge10 : (q11EdgeS003G020082P05AtanDown ^ 2) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (480340999815326893321 : Int) * (480340999815326893321 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (230727476103587870563509078330473314409041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P05AtanP1 * (q11EdgeS003G020082P05AtanDown ^ 2)) = N3.frac (230727476103587870563509078330473314409041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (230727476103587870563509078330473314409041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (230727476103587870563509078330473314409041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P05AtanP1 * (q11EdgeS003G020082P05AtanDown ^ 2)) = q11EdgeS003G020082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P05AtanDown ^ 2) 1 q11EdgeS003G020082P05AtanP1 q11EdgeS003G020082P05AtanP2 q11EdgeS003G020082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_71acc33ba89cea03 : q11EdgeS003G020082P05AtanP3 = N3.frac (110827866556464341526092208119112526449444697372576463564915161) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P05AtanP3_exact : (q11EdgeS003G020082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G020082P05AtanP3 = N3.frac (110827866556464341526092208119112526449444697372576463564915161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_71acc33ba89cea03
  have hBridge2 : q11EdgeS003G020082P05AtanP2 = N3.frac (230727476103587870563509078330473314409041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f09b75fcd11de3f5
  have hBridge3 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21916683139 : Int) * (-21916683139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (480340999815326893321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P05AtanDown ^ 2) = (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) := pow_two q11EdgeS003G020082P05AtanDown
  have hBridge10 : (q11EdgeS003G020082P05AtanDown ^ 2) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (230727476103587870563509078330473314409041 : Int) * (480340999815326893321 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (110827866556464341526092208119112526449444697372576463564915161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P05AtanP2 * (q11EdgeS003G020082P05AtanDown ^ 2)) = N3.frac (110827866556464341526092208119112526449444697372576463564915161) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110827866556464341526092208119112526449444697372576463564915161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (110827866556464341526092208119112526449444697372576463564915161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P05AtanP2 * (q11EdgeS003G020082P05AtanDown ^ 2)) = q11EdgeS003G020082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P05AtanDown ^ 2) 2 q11EdgeS003G020082P05AtanP2 q11EdgeS003G020082P05AtanP3 q11EdgeS003G020082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dda02e027c339be7 : q11EdgeS003G020082P05AtanP4 = N3.frac (53235168229131711849396741620435114055281177844837241387038229084892865831062539681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P05AtanP4_exact : (q11EdgeS003G020082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G020082P05AtanP4 = N3.frac (53235168229131711849396741620435114055281177844837241387038229084892865831062539681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dda02e027c339be7
  have hBridge2 : q11EdgeS003G020082P05AtanP3 = N3.frac (110827866556464341526092208119112526449444697372576463564915161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_71acc33ba89cea03
  have hBridge3 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21916683139 : Int) * (-21916683139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (480340999815326893321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P05AtanDown ^ 2) = (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) := pow_two q11EdgeS003G020082P05AtanDown
  have hBridge10 : (q11EdgeS003G020082P05AtanDown ^ 2) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110827866556464341526092208119112526449444697372576463564915161 : Int) * (480340999815326893321 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (53235168229131711849396741620435114055281177844837241387038229084892865831062539681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P05AtanP3 * (q11EdgeS003G020082P05AtanDown ^ 2)) = N3.frac (53235168229131711849396741620435114055281177844837241387038229084892865831062539681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53235168229131711849396741620435114055281177844837241387038229084892865831062539681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (53235168229131711849396741620435114055281177844837241387038229084892865831062539681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P05AtanP3 * (q11EdgeS003G020082P05AtanDown ^ 2)) = q11EdgeS003G020082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P05AtanDown ^ 2) 3 q11EdgeS003G020082P05AtanP3 q11EdgeS003G020082P05AtanP4 q11EdgeS003G020082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aad1fecb32e8b92f : q11EdgeS003G020082P05AtanP5 = N3.frac (25571033932518251699998128128795890273362203102838492105610930808805939258512750614005374617570016370601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P05AtanP5_exact : (q11EdgeS003G020082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G020082P05AtanP5 = N3.frac (25571033932518251699998128128795890273362203102838492105610930808805939258512750614005374617570016370601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aad1fecb32e8b92f
  have hBridge2 : q11EdgeS003G020082P05AtanP4 = N3.frac (53235168229131711849396741620435114055281177844837241387038229084892865831062539681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dda02e027c339be7
  have hBridge3 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21916683139 : Int) * (-21916683139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (480340999815326893321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P05AtanDown ^ 2) = (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) := pow_two q11EdgeS003G020082P05AtanDown
  have hBridge10 : (q11EdgeS003G020082P05AtanDown ^ 2) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53235168229131711849396741620435114055281177844837241387038229084892865831062539681 : Int) * (480340999815326893321 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (25571033932518251699998128128795890273362203102838492105610930808805939258512750614005374617570016370601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P05AtanP4 * (q11EdgeS003G020082P05AtanDown ^ 2)) = N3.frac (25571033932518251699998128128795890273362203102838492105610930808805939258512750614005374617570016370601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25571033932518251699998128128795890273362203102838492105610930808805939258512750614005374617570016370601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (25571033932518251699998128128795890273362203102838492105610930808805939258512750614005374617570016370601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P05AtanP4 * (q11EdgeS003G020082P05AtanDown ^ 2)) = q11EdgeS003G020082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P05AtanDown ^ 2) 4 q11EdgeS003G020082P05AtanP4 q11EdgeS003G020082P05AtanP5 q11EdgeS003G020082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_04cfd813051c939b : q11EdgeS003G020082P05AtanP6 = N3.frac (12282816005457467262516528880205619309767639904351147530884302455305666909650166169385836296156261935240988480040225127655921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P05AtanP6_exact : (q11EdgeS003G020082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G020082P05AtanP6 = N3.frac (12282816005457467262516528880205619309767639904351147530884302455305666909650166169385836296156261935240988480040225127655921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_04cfd813051c939b
  have hBridge2 : q11EdgeS003G020082P05AtanP5 = N3.frac (25571033932518251699998128128795890273362203102838492105610930808805939258512750614005374617570016370601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aad1fecb32e8b92f
  have hBridge3 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21916683139 : Int) * (-21916683139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (480340999815326893321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P05AtanDown ^ 2) = (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanDown) := pow_two q11EdgeS003G020082P05AtanDown
  have hBridge10 : (q11EdgeS003G020082P05AtanDown ^ 2) = N3.frac (480340999815326893321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25571033932518251699998128128795890273362203102838492105610930808805939258512750614005374617570016370601 : Int) * (480340999815326893321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (12282816005457467262516528880205619309767639904351147530884302455305666909650166169385836296156261935240988480040225127655921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P05AtanP5 * (q11EdgeS003G020082P05AtanDown ^ 2)) = N3.frac (12282816005457467262516528880205619309767639904351147530884302455305666909650166169385836296156261935240988480040225127655921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12282816005457467262516528880205619309767639904351147530884302455305666909650166169385836296156261935240988480040225127655921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (12282816005457467262516528880205619309767639904351147530884302455305666909650166169385836296156261935240988480040225127655921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P05AtanP5 * (q11EdgeS003G020082P05AtanDown ^ 2)) = q11EdgeS003G020082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P05AtanDown ^ 2) 5 q11EdgeS003G020082P05AtanP5 q11EdgeS003G020082P05AtanP6 q11EdgeS003G020082P05AtanP5_exact hBridge19
def q11EdgeS003G020082P05AtanSeries : QI := ⟨((-57847703151386655655628800807426366403822854477925875782959698097051963927975390034804418471876672363279670219449566142957304655032101310771379521866455127 : Rat) / (3465 * 2 ^ 507)), ((-57847703150066238187070935969079856249355427040055598068419801030694216633596583350845444847457007679662116137523218104921316457662360914464844164314671017 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS003G020082P05AtanShifted : QI := ⟨((28401927877866110029252228640617939384704818628302394723699875313963222207428246460149091730842551644244854919896978509700930814670896095965400104925688340270146496257369 : Rat) / (330448150634765625 * 2 ^ 507)), ((28401927877992034852198919509298388282909996624608263946962866954710272252941596513851919961431699898713888159702497428844141294565367386715384029104598241798888765498023 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS003G020082P05AtanPositive : QI := ⟨((189083921153525552005269611025795873068966438301885938256761050625974609378149727597932616055882446655961187204610275768367295899880734771178844598999884031183053464558937 : Rat) / (330448150634765625 * 2 ^ 507)), ((189083921153651476828908580852994396404402799299870740039986851390839043426077604299001966723272266134348099525831154667034909600020689194622123066265432902861318643229351 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS003G020082P05AtanValue : QI := ⟨((1501562104233 : Rat) / 1099511627776), ((1501562104235 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a0aa3d29ce06a885 : q11EdgeS003G020082P05AtanSeries.lo = N3.frac (-57847703151386655655628800807426366403822854477925875782959698097051963927975390034804418471876672363279670219449566142957304655032101310771379521866455127) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8bf29a3a8ab8a7cc : q11EdgeS003G020082P05AtanSeries.hi = N3.frac (-57847703150066238187070935969079856249355427040055598068419801030694216633596583350845444847457007679662116137523218104921316457662360914464844164314671017) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P05AtanSeries_exact : atser q11EdgeS003G020082P05AtanRatio = q11EdgeS003G020082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082P05AtanRatio q11EdgeS003G020082P05AtanDown q11EdgeS003G020082P05AtanUp q11EdgeS003G020082P05AtanH0 q11EdgeS003G020082P05AtanP6 q11EdgeS003G020082P05AtanSeries
    q11EdgeS003G020082P05AtanDown_exact q11EdgeS003G020082P05AtanUp_exact q11EdgeS003G020082P05AtanH0_exact q11EdgeS003G020082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P05AtanDown = N3.frac (-21916683139) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G020082P05AtanUp = N3.frac (-43833366277) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G020082P05AtanH0 = N3.frac (8733164270172135956245881312400613747811072528250161539179089427253336172645224627147428388815657729313750231386760350477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7634a070f1706159
  have hBridge7 : q11EdgeS003G020082P05AtanP6 = N3.frac (12282816005457467262516528880205619309767639904351147530884302455305666909650166169385836296156261935240988480040225127655921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_04cfd813051c939b
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-21916683139 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21916683138 rfl
  have hBridge11 : q11EdgeS003G020082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-21916683139 : Int) * (8733164270172135956245881312400613747811072528250161539179089427253336172645224627147428388815657729313750231386760350477 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-191401994110198892739869748697685722939902531437406416579752637151656359976512387614669605436366061935245695737091559161132996507303 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanH0) = N3.frac (-191401994110198892739869748697685722939902531437406416579752637151656359976512387614669605436366061935245695737091559161132996507303) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G020082P05AtanDown) = N3.frac (21916683139) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21916683139) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21916683139 : Int) * (12282816005457467262516528880205619309767639904351147530884302455305666909650166169385836296156261935240988480040225127655921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (269198586446249004734040495217609047579437251499516367825433473381974011049880033273126776337382156465363682122190840097060646374216019 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G020082P05AtanDown) * q11EdgeS003G020082P05AtanP6) = N3.frac (269198586446249004734040495217609047579437251499516367825433473381974011049880033273126776337382156465363682122190840097060646374216019) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (269198586446249004734040495217609047579437251499516367825433473381974011049880033273126776337382156465363682122190840097060646374216019 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (20707583572788384979541576555200695967649019346116643678879497952459539311529233328702059718260165881951052470937756930543126644170463 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G020082P05AtanDown) * q11EdgeS003G020082P05AtanP6) / (13 : Rat)) = N3.frac (20707583572788384979541576555200695967649019346116643678879497952459539311529233328702059718260165881951052470937756930543126644170463) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-191401994110198892739869748697685722939902531437406416579752637151656359976512387614669605436366061935245695737091559161132996507303 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (20707583572788384979541576555200695967649019346116643678879497952459539311529233328702059718260165881951052470937756930543126644170463 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-57847703151386655655628800807426366403822854477925875782959698097051963927975390034804418471876672363279670219449566142957304655032101310771379521866455127 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanH0) - (((-q11EdgeS003G020082P05AtanDown) * q11EdgeS003G020082P05AtanP6) / (13 : Rat))) = N3.frac (-57847703151386655655628800807426366403822854477925875782959698097051963927975390034804418471876672363279670219449566142957304655032101310771379521866455127) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-191401994110198892739869748697685722939902531437406416579752637151656359976512387614669605436366061935245695737091559161132996507303 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (20707583572788384979541576555200695967649019346116643678879497952459539311529233328702059718260165881951052470937756930543126644170463 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-57847703151386655512125246648002858495599728950385052727151994028463623233340469224259811042979085395374396371906616581036511031433445782107511877765146537 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanH0) + (((-q11EdgeS003G020082P05AtanDown) * q11EdgeS003G020082P05AtanP6) / (13 : Rat))) = N3.frac (-57847703151386655512125246648002858495599728950385052727151994028463623233340469224259811042979085395374396371906616581036511031433445782107511877765146537) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-43833366277 : Int) * 549755813888 - (-21916683139 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G020082P05AtanUp - q11EdgeS003G020082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-57847703151386655512125246648002858495599728950385052727151994028463623233340469224259811042979085395374396371906616581036511031433445782107511877765146537 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-57847703150066238187070935969079856249355427040055598068419801030694216633596583350845444847457007679662116137523218104921316457662360914464844164314671017 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanH0) + (((-q11EdgeS003G020082P05AtanDown) * q11EdgeS003G020082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P05AtanUp - q11EdgeS003G020082P05AtanDown)) = N3.frac (-57847703150066238187070935969079856249355427040055598068419801030694216633596583350845444847457007679662116137523218104921316457662360914464844164314671017) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G020082P05AtanSeries.lo = N3.frac (-57847703151386655655628800807426366403822854477925875782959698097051963927975390034804418471876672363279670219449566142957304655032101310771379521866455127) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0aa3d29ce06a885
  have hBridge53 : q11EdgeS003G020082P05AtanSeries.hi = N3.frac (-57847703150066238187070935969079856249355427040055598068419801030694216633596583350845444847457007679662116137523218104921316457662360914464844164314671017) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8bf29a3a8ab8a7cc
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-57847703151386655655628800807426366403822854477925875782959698097051963927975390034804418471876672363279670219449566142957304655032101310771379521866455127 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (-57847703151386655655628800807426366403822854477925875782959698097051963927975390034804418471876672363279670219449566142957304655032101310771379521866455127 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanH0) - (((-q11EdgeS003G020082P05AtanDown) * q11EdgeS003G020082P05AtanP6) / (13 : Rat))) = q11EdgeS003G020082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-57847703150066238187070935969079856249355427040055598068419801030694216633596583350845444847457007679662116137523218104921316457662360914464844164314671017 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (-57847703150066238187070935969079856249355427040055598068419801030694216633596583350845444847457007679662116137523218104921316457662360914464844164314671017 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G020082P05AtanDown * q11EdgeS003G020082P05AtanH0) + (((-q11EdgeS003G020082P05AtanDown) * q11EdgeS003G020082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P05AtanUp - q11EdgeS003G020082P05AtanDown)) = q11EdgeS003G020082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f10916804afda90a : q11EdgeS003G020082P05AtanShifted.lo = N3.frac (28401927877866110029252228640617939384704818628302394723699875313963222207428246460149091730842551644244854919896978509700930814670896095965400104925688340270146496257369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f10566f51d834855 : q11EdgeS003G020082P05AtanShifted.hi = N3.frac (28401927877992034852198919509298388282909996624608263946962866954710272252941596513851919961431699898713888159702497428844141294565367386715384029104598241798888765498023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P05AtanShifted_exact : atanS q11EdgeS003G020082P05AtanReduced = q11EdgeS003G020082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082P05AtanReduced q11EdgeS003G020082P05AtanRatio q11EdgeS003G020082P05AtanIndex q11EdgeS003G020082P05AtanSeries q11EdgeS003G020082P05AtanShifted
    q11EdgeS003G020082P05AtanIndex_exact q11EdgeS003G020082P05AtanRatio_exact q11EdgeS003G020082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G020082P05AtanSeries.lo = N3.frac (-57847703151386655655628800807426366403822854477925875782959698097051963927975390034804418471876672363279670219449566142957304655032101310771379521866455127) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0aa3d29ce06a885
  have hBridge9 : q11EdgeS003G020082P05AtanSeries.hi = N3.frac (-57847703150066238187070935969079856249355427040055598068419801030694216633596583350845444847457007679662116137523218104921316457662360914464844164314671017) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8bf29a3a8ab8a7cc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (-57847703151386655655628800807426366403822854477925875782959698097051963927975390034804418471876672363279670219449566142957304655032101310771379521866455127 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (28401927877866110029252228640617939384704818628302394723699875313963222207428246460149091730842551644244854919896978509700930814670896095965400104925688340270146496257369 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G020082P05AtanSeries.lo) = N3.frac (28401927877866110029252228640617939384704818628302394723699875313963222207428246460149091730842551644244854919896978509700930814670896095965400104925688340270146496257369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (-57847703150066238187070935969079856249355427040055598068419801030694216633596583350845444847457007679662116137523218104921316457662360914464844164314671017 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (28401927877992034852198919509298388282909996624608263946962866954710272252941596513851919961431699898713888159702497428844141294565367386715384029104598241798888765498023 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G020082P05AtanSeries.hi) = N3.frac (28401927877992034852198919509298388282909996624608263946962866954710272252941596513851919961431699898713888159702497428844141294565367386715384029104598241798888765498023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G020082P05AtanShifted.lo = N3.frac (28401927877866110029252228640617939384704818628302394723699875313963222207428246460149091730842551644244854919896978509700930814670896095965400104925688340270146496257369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f10916804afda90a
  have hBridge21 : q11EdgeS003G020082P05AtanShifted.hi = N3.frac (28401927877992034852198919509298388282909996624608263946962866954710272252941596513851919961431699898713888159702497428844141294565367386715384029104598241798888765498023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f10566f51d834855
  have hInt22 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (28401927877866110029252228640617939384704818628302394723699875313963222207428246460149091730842551644244854919896978509700930814670896095965400104925688340270146496257369 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (28401927877866110029252228640617939384704818628302394723699875313963222207428246460149091730842551644244854919896978509700930814670896095965400104925688340270146496257369 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G020082P05AtanSeries.lo) = q11EdgeS003G020082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (28401927877992034852198919509298388282909996624608263946962866954710272252941596513851919961431699898713888159702497428844141294565367386715384029104598241798888765498023 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (28401927877992034852198919509298388282909996624608263946962866954710272252941596513851919961431699898713888159702497428844141294565367386715384029104598241798888765498023 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G020082P05AtanSeries.hi) = q11EdgeS003G020082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G020082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0abde5439eaeec12 : q11EdgeS003G020082P05AtanPositive.lo = N3.frac (189083921153525552005269611025795873068966438301885938256761050625974609378149727597932616055882446655961187204610275768367295899880734771178844598999884031183053464558937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2c959872a90a9d8 : q11EdgeS003G020082P05AtanPositive.hi = N3.frac (189083921153651476828908580852994396404402799299870740039986851390839043426077604299001966723272266134348099525831154667034909600020689194622123066265432902861318643229351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P05AtanPositive_exact : atanP q11EdgeS003G020082P05AtanMagnitude = q11EdgeS003G020082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082P05AtanMagnitude q11EdgeS003G020082P05AtanReduced q11EdgeS003G020082P05AtanShifted q11EdgeS003G020082P05AtanPositive
    q11EdgeS003G020082P05AtanReduced_exact q11EdgeS003G020082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P05AtanMagnitude = N3.frac (945032152661560571197) (196623524862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (196623524862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196623524862499999999 rfl
  have hInt7 : (1 : Int) * 196623524862500000000 < (945032152661560571197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748408627799060571196 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082P05AtanShifted.lo = N3.frac (28401927877866110029252228640617939384704818628302394723699875313963222207428246460149091730842551644244854919896978509700930814670896095965400104925688340270146496257369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f10916804afda90a
  have hBridge24 : q11EdgeS003G020082P05AtanShifted.hi = N3.frac (28401927877992034852198919509298388282909996624608263946962866954710272252941596513851919961431699898713888159702497428844141294565367386715384029104598241798888765498023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f10566f51d834855
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (28401927877992034852198919509298388282909996624608263946962866954710272252941596513851919961431699898713888159702497428844141294565367386715384029104598241798888765498023 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (189083921153525552005269611025795873068966438301885938256761050625974609378149727597932616055882446655961187204610275768367295899880734771178844598999884031183053464558937 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P05AtanShifted.hi) = N3.frac (189083921153525552005269611025795873068966438301885938256761050625974609378149727597932616055882446655961187204610275768367295899880734771178844598999884031183053464558937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (28401927877866110029252228640617939384704818628302394723699875313963222207428246460149091730842551644244854919896978509700930814670896095965400104925688340270146496257369 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (189083921153651476828908580852994396404402799299870740039986851390839043426077604299001966723272266134348099525831154667034909600020689194622123066265432902861318643229351 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P05AtanShifted.lo) = N3.frac (189083921153651476828908580852994396404402799299870740039986851390839043426077604299001966723272266134348099525831154667034909600020689194622123066265432902861318643229351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082P05AtanPositive.lo = N3.frac (189083921153525552005269611025795873068966438301885938256761050625974609378149727597932616055882446655961187204610275768367295899880734771178844598999884031183053464558937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0abde5439eaeec12
  have hBridge46 : q11EdgeS003G020082P05AtanPositive.hi = N3.frac (189083921153651476828908580852994396404402799299870740039986851390839043426077604299001966723272266134348099525831154667034909600020689194622123066265432902861318643229351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2c959872a90a9d8
  have hInt47 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (189083921153525552005269611025795873068966438301885938256761050625974609378149727597932616055882446655961187204610275768367295899880734771178844598999884031183053464558937 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (189083921153525552005269611025795873068966438301885938256761050625974609378149727597932616055882446655961187204610275768367295899880734771178844598999884031183053464558937 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P05AtanShifted.hi) = q11EdgeS003G020082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (189083921153651476828908580852994396404402799299870740039986851390839043426077604299001966723272266134348099525831154667034909600020689194622123066265432902861318643229351 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (189083921153651476828908580852994396404402799299870740039986851390839043426077604299001966723272266134348099525831154667034909600020689194622123066265432902861318643229351 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P05AtanShifted.lo) = q11EdgeS003G020082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082P05AtanValue_exact : atanI q11EdgeS003G020082P05AtanArgument = q11EdgeS003G020082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082P05AtanArgument q11EdgeS003G020082P05AtanMagnitude q11EdgeS003G020082P05AtanPositive q11EdgeS003G020082P05AtanValue
    q11EdgeS003G020082P05AtanMagnitude_exact q11EdgeS003G020082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P05AtanArgument = N3.frac (945032152661560571197) (196623524862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (196623524862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196623524862499999999 rfl
  have hInt7 : (0 : Int) * 196623524862500000000 ≤ (945032152661560571197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 945032152661560571197 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P05AtanPositive.lo = N3.frac (189083921153525552005269611025795873068966438301885938256761050625974609378149727597932616055882446655961187204610275768367295899880734771178844598999884031183053464558937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0abde5439eaeec12
  have hBridge10 : q11EdgeS003G020082P05AtanPositive.hi = N3.frac (189083921153651476828908580852994396404402799299870740039986851390839043426077604299001966723272266134348099525831154667034909600020689194622123066265432902861318643229351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2c959872a90a9d8
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1501562104233 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) ≤ (189083921153525552005269611025795873068966438301885938256761050625974609378149727597932616055882446655961187204610275768367295899880734771178844598999884031183053464558937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 55805020086445691735348203351745960933522951206737541976046863410634243665474755865130954433634004144707573643352499435338443462235410583167730326491857843233146758234112 rfl
  have hInt13 : (189083921153525552005269611025795873068966438301885938256761050625974609378149727597932616055882446655961187204610275768367295899880734771178844598999884031183053464558937 : Int) * 1099511627776 < ((1501562104233 : Int)+1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 82650771617169195710888396984040551059038873616739258506858466062670243694659488918444861849437991760173070405744127103320465155092383446736851559460142156766853241765887 rfl
  have hBridge14 : (rdn q11EdgeS003G020082P05AtanPositive.lo) = N3.frac (1501562104233) 1099511627776 := root129_rdn_cert (1501562104233 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1501562104235 : Int)-1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) < (189083921153651476828908580852994396404402799299870740039986851390839043426077604299001966723272266134348099525831154667034909600020689194622123066265432902861318643229351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 55805036199520242739909433465113593093190390766568432630301241943506267745527223246687513962547225279986075105653969911119181979478298902457119985589349402919519310053375 rfl
  have hInt17 : (189083921153651476828908580852994396404402799299870740039986851390839043426077604299001966723272266134348099525831154667034909600020689194622123066265432902861318643229351 : Int) * 1099511627776 ≤ (1501562104235 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 82650755504094644706327166870672918899371434056908367852604087529798219614607021536888302320524770624894568943442656627539726637849495127447461900362650597080480689946624 rfl
  have hBridge18 : (rup q11EdgeS003G020082P05AtanPositive.hi) = N3.frac (1501562104235) 1099511627776 := root129_rup_cert (1501562104235 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082P05AtanValue.lo = N3.frac (1501562104233) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G020082P05AtanValue.hi = N3.frac (1501562104235) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1501562104233 : Int) * 1099511627776 = (1501562104233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082P05AtanPositive.lo) = q11EdgeS003G020082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1501562104235 : Int) * 1099511627776 = (1501562104235 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082P05AtanPositive.hi) = q11EdgeS003G020082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082P05 : EV := ⟨⟨((-489354711347 : Rat) / 1099511627776), ((-30584669459 : Rat) / 68719476736)⟩, ⟨((457352143361 : Rat) / 1099511627776), ((228676071681 : Rat) / 549755813888)⟩, ⟨((1501562104233 : Rat) / 1099511627776), ((1501562104235 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G020082P05AtU_exact : edge q11EdgeS003G020082P05U q11EdgeS003G020082Y = q11EdgeS003G020082P05 := by
  refine q11Edge082_exact q11EdgeS003G020082P05U q11EdgeS003G020082Y q11EdgeS003G020082P05LogArgument q11EdgeS003G020082P05AtanArgument q11EdgeS003G020082P05LogValue q11EdgeS003G020082P05AtanValue q11EdgeS003G020082P05
    q11EdgeS003G020082P05LogArgument_exact q11EdgeS003G020082P05AtanArgument_exact q11EdgeS003G020082P05LogValue_exact q11EdgeS003G020082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P05U = N3.frac (945032152661560571197) (636795598262231202500) := rfl
  have hBridge5 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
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
  have hInt17 : 0 < (636795598262231202500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636795598262231202499 rfl
  have hInt18 : (0 : Int) * 636795598262231202500 ≤ (945032152661560571197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 945032152661560571197 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082P05LogValue.lo = N3.frac (457352143361) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G020082P05LogValue.hi = N3.frac (228676071681) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (457352143361 : Int) * (1099511627776 : Int) = (457352143361 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P05LogValue.lo) = N3.frac (457352143361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (228676071681 : Int) * (549755813888 : Int) = (228676071681 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P05LogValue.hi) = N3.frac (228676071681) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082P05AtanValue.lo = N3.frac (1501562104233) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G020082P05AtanValue.hi = N3.frac (1501562104235) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((457352143361 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-642159484415 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P05LogValue.lo) - (1 : Rat)) = N3.frac (-642159484415) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (140032832961179517272486576128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (945032152661560571197 : Int) * (-642159484415 : Int) * (140032832961179517272486576128000 : Int) = (-121372271981749061277831683878951 : Int) * 636795598262231202500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P05LogValue.lo) - (1 : Rat))) = N3.frac (-121372271981749061277831683878951) (140032832961179517272486576128000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (1501562104233 : Int) * (4376026030036859914765205504 : Int) = (1845265210839031824956015625 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082P05AtanValue.lo) = N3.frac (1845265210839031824956015625) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (140032832961179517272486576128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (140032832961179517272486576128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-121372271981749061277831683878951 : Int) * 4376026030036859914765205504 + (1845265210839031824956015625 : Int) * 140032832961179517272486576128000) * (140032832961179517272486576128000 : Int) = (-62323785234900042879239183878951 : Int) * 140032832961179517272486576128000 * 4376026030036859914765205504 := rfl
  have hBridge57 : ((q11EdgeS003G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P05AtanValue.lo)) = N3.frac (-62323785234900042879239183878951) (140032832961179517272486576128000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((228676071681 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-321079742207 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P05LogValue.hi) - (1 : Rat)) = N3.frac (-321079742207) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (350082082402948793181216440320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (945032152661560571197 : Int) * (-321079742207 : Int) * (350082082402948793181216440320000 : Int) = (-303430679953900137118248429411779 : Int) * 636795598262231202500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P05LogValue.hi) - (1 : Rat))) = N3.frac (-303430679953900137118248429411779) (350082082402948793181216440320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (1501562104235 : Int) * (4376026030036859914765205504 : Int) = (1845265210841489619016796875 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082P05AtanValue.hi) = N3.frac (1845265210841489619016796875) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (350082082402948793181216440320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (350082082402948793181216440320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-303430679953900137118248429411779 : Int) * 4376026030036859914765205504 + (1845265210841489619016796875 : Int) * 350082082402948793181216440320000) * (350082082402948793181216440320000 : Int) = (-155809463086580967596904679411779 : Int) * 350082082402948793181216440320000 * 4376026030036859914765205504 := rfl
  have hBridge77 : ((q11EdgeS003G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P05AtanValue.hi)) = N3.frac (-155809463086580967596904679411779) (350082082402948793181216440320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (140032832961179517272486576128000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-489354711347 : Int) * 140032832961179517272486576128000 ≤ (-62323785234900042879239183878951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33889260721996342862589171073024 rfl
  have hInt80 : (-62323785234900042879239183878951 : Int) * 1099511627776 < ((-489354711347 : Int)+1) * 140032832961179517272486576128000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106143572239183174409897405054975 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P05AtanValue.lo))) = N3.frac (-489354711347) 1099511627776 := root129_rdn_cert (-489354711347 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (350082082402948793181216440320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-489354711344 : Int)-1) * 350082082402948793181216440320000 < (-155809463086580967596904679411779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120285759116500349605456952426495 rfl
  have hInt84 : (-155809463086580967596904679411779 : Int) * 1099511627776 ≤ (-489354711344 : Int) * 350082082402948793181216440320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229796323286448443575759487893504 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P05AtanValue.hi))) = N3.frac (-489354711344) 1099511627776 := root129_rup_cert (-489354711344 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082P05.g.lo = N3.frac (-489354711347) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-489354711347 : Int) * 1099511627776 = (-489354711347 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P05AtanValue.lo))) = q11EdgeS003G020082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082P05.g.hi = N3.frac (-30584669459) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-489354711344 : Int) * 68719476736 = (-30584669459 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P05AtanValue.hi))) = q11EdgeS003G020082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082P05.l.lo = N3.frac (457352143361) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (457352143361 : Int) * 1099511627776 = (457352143361 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P05LogValue.lo) = q11EdgeS003G020082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082P05.l.hi = N3.frac (228676071681) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (228676071681 : Int) * 549755813888 = (228676071681 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P05LogValue.hi) = q11EdgeS003G020082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082P05.a.lo = N3.frac (1501562104233) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1501562104233 : Int) * 1099511627776 = (1501562104233 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G020082P05AtanValue.lo = q11EdgeS003G020082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082P05.a.hi = N3.frac (1501562104235) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1501562104235 : Int) * 1099511627776 = (1501562104235 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G020082P05AtanValue.hi = q11EdgeS003G020082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082P05_exact : edge (q11EdgeS003G020082X - pinnedEdge 5) q11EdgeS003G020082Y = q11EdgeS003G020082P05 := by
  rw [q11EdgeS003G020082P05U_exact]
  exact q11EdgeS003G020082P05AtU_exact

end Li2Lean.P0.Q11Data
end
