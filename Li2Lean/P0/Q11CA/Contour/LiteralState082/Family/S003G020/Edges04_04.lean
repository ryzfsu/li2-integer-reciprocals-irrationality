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
def q11EdgeS003G020082P04U : Rat := ((2049263204888678943019 : Rat) / 1273591196524462405000)
def q11EdgeS003G020082P04LogArgument : Rat := ((4354122925028036355562274009517367048834361 : Rat) / 1622034535864611819557033574258384025000000)
def q11EdgeS003G020082P04AtanArgument : Rat := ((2049263204888678943019 : Rat) / 393247049725000000000)
theorem q11EdgeS003G020082P04U_exact : q11EdgeS003G020082X - pinnedEdge 4 = q11EdgeS003G020082P04U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 32 - (24 : Int) * 1273591196524462405000) * (1273591196524462405000 : Int) = (2049263204888678943019 : Int) * 1273591196524462405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G020082X - pinnedEdge 4) = N3.frac (2049263204888678943019) (1273591196524462405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082P04U = N3.frac (2049263204888678943019) (1273591196524462405000) := rfl
  have hInt9 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2049263204888678943019 : Int) * 1273591196524462405000 = (2049263204888678943019 : Int) * 1273591196524462405000 := rfl
  have hBridge12 : (q11EdgeS003G020082X - pinnedEdge 4) = q11EdgeS003G020082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082P04LogArgument_exact : q11EdgeS003G020082P04U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082P04LogArgument := by
  have hBridge1 : q11EdgeS003G020082P04U = N3.frac (2049263204888678943019) (1273591196524462405000) := rfl
  have hInt2 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2049263204888678943019 : Int) * (2049263204888678943019 : Int) * (1622034535864611819557033574258384025000000 : Int) = (4199479682910619732986649009517367048834361 : Int) * 1273591196524462405000 * 1273591196524462405000 := rfl
  have hBridge6 : (q11EdgeS003G020082P04U * q11EdgeS003G020082P04U) = N3.frac (4199479682910619732986649009517367048834361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04U ^ 2) = (q11EdgeS003G020082P04U * q11EdgeS003G020082P04U) := pow_two q11EdgeS003G020082P04U
  have hBridge8 : (q11EdgeS003G020082P04U ^ 2) = N3.frac (4199479682910619732986649009517367048834361) (1622034535864611819557033574258384025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt10 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64881381434584472782281342970335361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78649409945000000 : Int) * (78649409945000000 : Int) * (64881381434584472782281342970335361 : Int) = (6185729684696664903025000000000000 : Int) * 254718239304892481 * 254718239304892481 := rfl
  have hBridge14 : (q11EdgeS003G020082Y * q11EdgeS003G020082Y) = N3.frac (6185729684696664903025000000000000) (64881381434584472782281342970335361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G020082Y ^ 2) = (q11EdgeS003G020082Y * q11EdgeS003G020082Y) := pow_two q11EdgeS003G020082Y
  have hBridge16 : (q11EdgeS003G020082Y ^ 2) = N3.frac (6185729684696664903025000000000000) (64881381434584472782281342970335361) := hBridge15.trans hBridge14
  have hInt17 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64881381434584472782281342970335361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4199479682910619732986649009517367048834361 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 1622034535864611819557033574258384025000000) * (1622034535864611819557033574258384025000000 : Int) = (4354122925028036355562274009517367048834361 : Int) * 1622034535864611819557033574258384025000000 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082P04U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (4354122925028036355562274009517367048834361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082P04LogArgument = N3.frac (4354122925028036355562274009517367048834361) (1622034535864611819557033574258384025000000) := rfl
  have hInt23 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4354122925028036355562274009517367048834361 : Int) * 1622034535864611819557033574258384025000000 = (4354122925028036355562274009517367048834361 : Int) * 1622034535864611819557033574258384025000000 := rfl
  have hBridge26 : ((q11EdgeS003G020082P04U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082P04AtanArgument_exact : q11EdgeS003G020082P04U / q11EdgeS003G020082Y = q11EdgeS003G020082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G020082P04U = N3.frac (2049263204888678943019) (1273591196524462405000) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2049263204888678943019 : Int) * 254718239304892481 * (393247049725000000000 : Int) = (2049263204888678943019 : Int) * 1273591196524462405000 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082P04U / q11EdgeS003G020082Y) = N3.frac (2049263204888678943019) (393247049725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082P04AtanArgument = N3.frac (2049263204888678943019) (393247049725000000000) := rfl
  have hInt10 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2049263204888678943019 : Int) * 393247049725000000000 = (2049263204888678943019 : Int) * 393247049725000000000 := rfl
  have hBridge13 : (q11EdgeS003G020082P04U / q11EdgeS003G020082Y) = q11EdgeS003G020082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082P04LogK : Int := 2
def q11EdgeS003G020082P04LogDown : Rat := ((737870969911 : Rat) / 1099511627776)
def q11EdgeS003G020082P04LogUp : Rat := ((92233871239 : Rat) / 137438953472)
def q11EdgeS003G020082P04LogY : Rat := ((-361640657865 : Rat) / 1837382597687)
theorem q11EdgeS003G020082P04LogK_exact : logRed q11EdgeS003G020082P04LogArgument = q11EdgeS003G020082P04LogK := by
  have hBridge1 : q11EdgeS003G020082P04LogArgument = N3.frac (4354122925028036355562274009517367048834361) (1622034535864611819557033574258384025000000) := rfl
  have hInt2 : (1622034535864611819557033574258384025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (269755587516219165748313762324813777479241 : Int) * 4354122925028036355562274009517367048834361 + (-724120825906270372726472321925197500934157 : Int) * 1622034535864611819557033574258384025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082P04LogArgument.num = (4354122925028036355562274009517367048834361 : Int) ∧ q11EdgeS003G020082P04LogArgument.den = (1622034535864611819557033574258384025000000 : Nat) := N3.canonical hInt2 (269755587516219165748313762324813777479241) (-724120825906270372726472321925197500934157) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4354122925028036355562274009517367048834361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4354122925028036355562274009517367048834361 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4354122925028036355562274009517367048834361 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1622034535864611819557033574258384025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1622034535864611819557033574258384025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1622034535864611819557033574258384025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3244069071729223639114067148516768050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4354122925028036355562274009517367048834361 : Int) * 1 * (3244069071729223639114067148516768050000000 : Int) = (4354122925028036355562274009517367048834361 : Int) * 1622034535864611819557033574258384025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082P04LogArgument / pow2z (1 : Int)) = N3.frac (4354122925028036355562274009517367048834361) (3244069071729223639114067148516768050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3244069071729223639114067148516768050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3244069071729223639114067148516768049999999 rfl
  have hInt41 : (4 : Int) * 3244069071729223639114067148516768050000000 < (4354122925028036355562274009517367048834361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86092488167214510230553434485028946503082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G020082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G020082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4354122925028036355562274009517367048834361 : Int) - (Nat.log2 1622034535864611819557033574258384025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G020082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G020082P04LogDown_exact : rdn (q11EdgeS003G020082P04LogArgument / pow2z q11EdgeS003G020082P04LogK) = q11EdgeS003G020082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G020082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P04LogArgument = N3.frac (4354122925028036355562274009517367048834361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6488138143458447278228134297033536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4354122925028036355562274009517367048834361 : Int) * 1 * (6488138143458447278228134297033536100000000 : Int) = (4354122925028036355562274009517367048834361 : Int) * 1622034535864611819557033574258384025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P04LogArgument / pow2z q11EdgeS003G020082P04LogK) = N3.frac (4354122925028036355562274009517367048834361) (6488138143458447278228134297033536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6488138143458447278228134297033536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (737870969911 : Int) * 6488138143458447278228134297033536100000000 ≤ (4354122925028036355562274009517367048834361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4135310628931080660478907804501259410811136 rfl
  have hInt18 : (4354122925028036355562274009517367048834361 : Int) * 1099511627776 < ((737870969911 : Int)+1) * 6488138143458447278228134297033536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2352827514527366617749226492532276689188863 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082P04LogArgument / pow2z q11EdgeS003G020082P04LogK)) = N3.frac (737870969911) 1099511627776 := root129_rdn_cert (737870969911 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P04LogDown = N3.frac (737870969911) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (737870969911 : Int) * 1099511627776 = (737870969911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082P04LogArgument / pow2z q11EdgeS003G020082P04LogK)) = q11EdgeS003G020082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P04LogUp_exact : rup (q11EdgeS003G020082P04LogArgument / pow2z q11EdgeS003G020082P04LogK) = q11EdgeS003G020082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G020082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P04LogArgument = N3.frac (4354122925028036355562274009517367048834361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6488138143458447278228134297033536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4354122925028036355562274009517367048834361 : Int) * 1 * (6488138143458447278228134297033536100000000 : Int) = (4354122925028036355562274009517367048834361 : Int) * 1622034535864611819557033574258384025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P04LogArgument / pow2z q11EdgeS003G020082P04LogK) = N3.frac (4354122925028036355562274009517367048834361) (6488138143458447278228134297033536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6488138143458447278228134297033536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((737870969912 : Int)-1) * 6488138143458447278228134297033536100000000 < (4354122925028036355562274009517367048834361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4135310628931080660478907804501259410811135 rfl
  have hInt18 : (4354122925028036355562274009517367048834361 : Int) * 1099511627776 ≤ (737870969912 : Int) * 6488138143458447278228134297033536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2352827514527366617749226492532276689188864 rfl
  have hBridge19 : (rup (q11EdgeS003G020082P04LogArgument / pow2z q11EdgeS003G020082P04LogK)) = N3.frac (737870969912) 1099511627776 := root129_rup_cert (737870969912 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P04LogUp = N3.frac (92233871239) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (737870969912 : Int) * 137438953472 = (92233871239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082P04LogArgument / pow2z q11EdgeS003G020082P04LogK)) = q11EdgeS003G020082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P04LogY_exact : logCoordinate q11EdgeS003G020082P04LogDown = q11EdgeS003G020082P04LogY := by
  have hBridge1 : q11EdgeS003G020082P04LogDown = N3.frac (737870969911) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737870969911 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-361640657865 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082P04LogDown - (1 : Rat)) = N3.frac (-361640657865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((737870969911 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1837382597687 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082P04LogDown + (1 : Rat)) = N3.frac (1837382597687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-361640657865 : Int) * 1099511627776 * (1837382597687 : Int) = (-361640657865 : Int) * 1099511627776 * (1837382597687 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082P04LogDown - (1 : Rat)) / (q11EdgeS003G020082P04LogDown + (1 : Rat))) = N3.frac (-361640657865) (1837382597687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082P04LogDown = ((q11EdgeS003G020082P04LogDown - (1 : Rat)) / (q11EdgeS003G020082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082P04LogDown = N3.frac (-361640657865) (1837382597687) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hInt23 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-361640657865 : Int) * 1837382597687 = (-361640657865 : Int) * 1837382597687 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082P04LogDown = q11EdgeS003G020082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082P04LogH0 : Rat := ((4887572915714398075215430325815216782114738572110713470463812046168817331731287590543998036958529067134108096720156648948164 : Rat) / 4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339)
def q11EdgeS003G020082P04LogH1 : Rat := ((1463018991873789149773235158596353802423453985190535493084295035487488152424527471465325031004656171 : Rat) / 4286577991583545145012426643666418298356786002815743470132577152424724167417488255874594445757476193)
def q11EdgeS003G020082P04LogH2 : Rat := ((435319182490138226849246429823598542508735218817306003736432534662488139424 : Rat) / 2116217405081968879314096296267473247370092796972790264191409830632227111495)
def q11EdgeS003G020082P04LogH3 : Rat := ((18466639140156680308805465255739196238423677408753 : Rat) / 125369265116320803128455640435455206080524834510571)
def q11EdgeS003G020082P04LogH4 : Rat := ((38312778601902578952473684 : Rat) / 334221506218019781677246931)
def q11EdgeS003G020082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P04LogP1 : Rat := ((130783965421029986358225 : Rat) / 3375974810283028097749969)
def q11EdgeS003G020082P04LogP2 : Rat := ((17104445611249167176915401137057129598025150625 : Rat) / 11397205919665527557132330948677746007320439500961)
def q11EdgeS003G020082P04LogP3 : Rat := ((2236987223367499188714090958367923616218652296638733170544200832640625 : Rat) / 38476680092399434169347205386681331770365323581323459348934724193313220209)
def q11EdgeS003G020082P04LogP4 : Rat := ((292562059668180896172253871276134450427692350857727683433392185464413036544192030053937890625 : Rat) / 129896302775258943788255352838376312071417757661083135458562944012870429315681462299230134719923521)
def q11EdgeS003G020082P04LogP5 : Rat := ((38262426295148681929689095457598075843171884280927045328080110348834346493457471324261180010638067425785182119140625 : Rat) / 438526646118171588935591602868698489131648545738796923054638932869846035579029408381344376743548872216430917039935860120849)
def q11EdgeS003G020082P04LogP6 : Rat := ((5004111837509433708367630201563255164268794888956480217053624877096114042297892208831409833237877383237415944444526300309249540410400390625 : Rat) / 1480454910932846929967731895930755612105048437244851859506811771414670898471794824923014037839747678232305799243918446512732177727275739573326003681)
theorem q11EdgeS003G020082P04LogH6_exact : hsum (q11EdgeS003G020082P04LogY ^ 2) 6 0 = q11EdgeS003G020082P04LogH6 := by
  have hBridge1 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hInt2 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361640657865 : Int) * (-361640657865 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1837382597687 * 1837382597687 := rfl
  have hBridge6 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04LogY ^ 2) = (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) := pow_two q11EdgeS003G020082P04LogY
  have hBridge8 : (q11EdgeS003G020082P04LogY ^ 2) = N3.frac (130783965421029986358225) (3375974810283028097749969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082P04LogH5_exact : hsum (q11EdgeS003G020082P04LogY ^ 2) 5 1 = q11EdgeS003G020082P04LogH5 := by
  have hBridge1 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hInt2 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361640657865 : Int) * (-361640657865 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1837382597687 * 1837382597687 := rfl
  have hBridge6 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04LogY ^ 2) = (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) := pow_two q11EdgeS003G020082P04LogY
  have hBridge8 : (q11EdgeS003G020082P04LogY ^ 2) = N3.frac (130783965421029986358225) (3375974810283028097749969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130783965421029986358225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3375974810283028097749969 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH6)) = q11EdgeS003G020082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P04LogY ^ 2) 5 0 q11EdgeS003G020082P04LogH6 q11EdgeS003G020082P04LogH5 q11EdgeS003G020082P04LogH6_exact hBridge32
theorem q11EdgeS003G020082P04LogH4_exact : hsum (q11EdgeS003G020082P04LogY ^ 2) 4 2 = q11EdgeS003G020082P04LogH4 := by
  have hBridge1 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hInt2 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361640657865 : Int) * (-361640657865 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1837382597687 * 1837382597687 := rfl
  have hBridge6 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04LogY ^ 2) = (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) := pow_two q11EdgeS003G020082P04LogY
  have hBridge8 : (q11EdgeS003G020082P04LogY ^ 2) = N3.frac (130783965421029986358225) (3375974810283028097749969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P04LogH4 = N3.frac (38312778601902578952473684) (334221506218019781677246931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37135722913113309075249659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130783965421029986358225 : Int) * (1 : Int) * (37135722913113309075249659 : Int) = (130783965421029986358225 : Int) * 3375974810283028097749969 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH5) = N3.frac (130783965421029986358225) (37135722913113309075249659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37135722913113309075249659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (334221506218019781677246931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37135722913113309075249659 + (130783965421029986358225 : Int) * 9) * (334221506218019781677246931 : Int) = (38312778601902578952473684 : Int) * 9 * 37135722913113309075249659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH5)) = N3.frac (38312778601902578952473684) (334221506218019781677246931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334221506218019781677246931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334221506218019781677246931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38312778601902578952473684 : Int) * 334221506218019781677246931 = (38312778601902578952473684 : Int) * 334221506218019781677246931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH5)) = q11EdgeS003G020082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P04LogY ^ 2) 4 1 q11EdgeS003G020082P04LogH5 q11EdgeS003G020082P04LogH4 q11EdgeS003G020082P04LogH5_exact hBridge32
theorem q11EdgeS003G020082P04LogH3_exact : hsum (q11EdgeS003G020082P04LogY ^ 2) 3 3 = q11EdgeS003G020082P04LogH3 := by
  have hBridge1 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hInt2 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361640657865 : Int) * (-361640657865 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1837382597687 * 1837382597687 := rfl
  have hBridge6 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04LogY ^ 2) = (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) := pow_two q11EdgeS003G020082P04LogY
  have hBridge8 : (q11EdgeS003G020082P04LogY ^ 2) = N3.frac (130783965421029986358225) (3375974810283028097749969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P04LogH3 = N3.frac (18466639140156680308805465255739196238423677408753) (125369265116320803128455640435455206080524834510571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P04LogH4 = N3.frac (38312778601902578952473684) (334221506218019781677246931) := rfl
  have hInt19 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (334221506218019781677246931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125369265116320803128455640435455206080524834510571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130783965421029986358225 : Int) * (38312778601902578952473684 : Int) * (125369265116320803128455640435455206080524834510571 : Int) = (556744123539422719026088050674166798348701050100 : Int) * 3375974810283028097749969 * 334221506218019781677246931 := rfl
  have hBridge23 : ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH4) = N3.frac (556744123539422719026088050674166798348701050100) (125369265116320803128455640435455206080524834510571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125369265116320803128455640435455206080524834510571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125369265116320803128455640435455206080524834510571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125369265116320803128455640435455206080524834510571 + (556744123539422719026088050674166798348701050100 : Int) * 7) * (125369265116320803128455640435455206080524834510571 : Int) = (18466639140156680308805465255739196238423677408753 : Int) * 7 * 125369265116320803128455640435455206080524834510571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH4)) = N3.frac (18466639140156680308805465255739196238423677408753) (125369265116320803128455640435455206080524834510571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125369265116320803128455640435455206080524834510571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125369265116320803128455640435455206080524834510571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18466639140156680308805465255739196238423677408753 : Int) * 125369265116320803128455640435455206080524834510571 = (18466639140156680308805465255739196238423677408753 : Int) * 125369265116320803128455640435455206080524834510571 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH4)) = q11EdgeS003G020082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P04LogY ^ 2) 3 2 q11EdgeS003G020082P04LogH4 q11EdgeS003G020082P04LogH3 q11EdgeS003G020082P04LogH4_exact hBridge32
theorem q11EdgeS003G020082P04LogH2_exact : hsum (q11EdgeS003G020082P04LogY ^ 2) 2 4 = q11EdgeS003G020082P04LogH2 := by
  have hBridge1 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hInt2 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361640657865 : Int) * (-361640657865 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1837382597687 * 1837382597687 := rfl
  have hBridge6 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04LogY ^ 2) = (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) := pow_two q11EdgeS003G020082P04LogY
  have hBridge8 : (q11EdgeS003G020082P04LogY ^ 2) = N3.frac (130783965421029986358225) (3375974810283028097749969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P04LogH2 = N3.frac (435319182490138226849246429823598542508735218817306003736432534662488139424) (2116217405081968879314096296267473247370092796972790264191409830632227111495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P04LogH3 = N3.frac (18466639140156680308805465255739196238423677408753) (125369265116320803128455640435455206080524834510571) := rfl
  have hInt19 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125369265116320803128455640435455206080524834510571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (423243481016393775862819259253494649474018559394558052838281966126445422299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130783965421029986358225 : Int) * (18466639140156680308805465255739196238423677408753 : Int) * (423243481016393775862819259253494649474018559394558052838281966126445422299 : Int) = (2415140294748890197285434114020778606943331884549590179630113707208543425 : Int) * 3375974810283028097749969 * 125369265116320803128455640435455206080524834510571 := rfl
  have hBridge23 : ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH3) = N3.frac (2415140294748890197285434114020778606943331884549590179630113707208543425) (423243481016393775862819259253494649474018559394558052838281966126445422299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (423243481016393775862819259253494649474018559394558052838281966126445422299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2116217405081968879314096296267473247370092796972790264191409830632227111495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 423243481016393775862819259253494649474018559394558052838281966126445422299 + (2415140294748890197285434114020778606943331884549590179630113707208543425 : Int) * 5) * (2116217405081968879314096296267473247370092796972790264191409830632227111495 : Int) = (435319182490138226849246429823598542508735218817306003736432534662488139424 : Int) * 5 * 423243481016393775862819259253494649474018559394558052838281966126445422299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH3)) = N3.frac (435319182490138226849246429823598542508735218817306003736432534662488139424) (2116217405081968879314096296267473247370092796972790264191409830632227111495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2116217405081968879314096296267473247370092796972790264191409830632227111495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2116217405081968879314096296267473247370092796972790264191409830632227111495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (435319182490138226849246429823598542508735218817306003736432534662488139424 : Int) * 2116217405081968879314096296267473247370092796972790264191409830632227111495 = (435319182490138226849246429823598542508735218817306003736432534662488139424 : Int) * 2116217405081968879314096296267473247370092796972790264191409830632227111495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH3)) = q11EdgeS003G020082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P04LogY ^ 2) 2 3 q11EdgeS003G020082P04LogH3 q11EdgeS003G020082P04LogH2 q11EdgeS003G020082P04LogH3_exact hBridge32
theorem q11EdgeS003G020082P04LogH1_exact : hsum (q11EdgeS003G020082P04LogY ^ 2) 1 5 = q11EdgeS003G020082P04LogH1 := by
  have hBridge1 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hInt2 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361640657865 : Int) * (-361640657865 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1837382597687 * 1837382597687 := rfl
  have hBridge6 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04LogY ^ 2) = (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) := pow_two q11EdgeS003G020082P04LogY
  have hBridge8 : (q11EdgeS003G020082P04LogY ^ 2) = N3.frac (130783965421029986358225) (3375974810283028097749969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P04LogH1 = N3.frac (1463018991873789149773235158596353802423453985190535493084295035487488152424527471465325031004656171) (4286577991583545145012426643666418298356786002815743470132577152424724167417488255874594445757476193) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P04LogH2 = N3.frac (435319182490138226849246429823598542508735218817306003736432534662488139424) (2116217405081968879314096296267473247370092796972790264191409830632227111495) := rfl
  have hInt19 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2116217405081968879314096296267473247370092796972790264191409830632227111495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1428859330527848381670808881222139432785595334271914490044192384141574722472496085291531481919158731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130783965421029986358225 : Int) * (435319182490138226849246429823598542508735218817306003736432534662488139424 : Int) * (1428859330527848381670808881222139432785595334271914490044192384141574722472496085291531481919158731 : Int) = (11386553781980256034142092458071456545952883639540334346700883781971143317343795391264516361832480 : Int) * 3375974810283028097749969 * 2116217405081968879314096296267473247370092796972790264191409830632227111495 := rfl
  have hBridge23 : ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH2) = N3.frac (11386553781980256034142092458071456545952883639540334346700883781971143317343795391264516361832480) (1428859330527848381670808881222139432785595334271914490044192384141574722472496085291531481919158731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1428859330527848381670808881222139432785595334271914490044192384141574722472496085291531481919158731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4286577991583545145012426643666418298356786002815743470132577152424724167417488255874594445757476193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1428859330527848381670808881222139432785595334271914490044192384141574722472496085291531481919158731 + (11386553781980256034142092458071456545952883639540334346700883781971143317343795391264516361832480 : Int) * 3) * (4286577991583545145012426643666418298356786002815743470132577152424724167417488255874594445757476193 : Int) = (1463018991873789149773235158596353802423453985190535493084295035487488152424527471465325031004656171 : Int) * 3 * 1428859330527848381670808881222139432785595334271914490044192384141574722472496085291531481919158731 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH2)) = N3.frac (1463018991873789149773235158596353802423453985190535493084295035487488152424527471465325031004656171) (4286577991583545145012426643666418298356786002815743470132577152424724167417488255874594445757476193) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4286577991583545145012426643666418298356786002815743470132577152424724167417488255874594445757476193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4286577991583545145012426643666418298356786002815743470132577152424724167417488255874594445757476193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1463018991873789149773235158596353802423453985190535493084295035487488152424527471465325031004656171 : Int) * 4286577991583545145012426643666418298356786002815743470132577152424724167417488255874594445757476193 = (1463018991873789149773235158596353802423453985190535493084295035487488152424527471465325031004656171 : Int) * 4286577991583545145012426643666418298356786002815743470132577152424724167417488255874594445757476193 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH2)) = q11EdgeS003G020082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P04LogY ^ 2) 1 4 q11EdgeS003G020082P04LogH2 q11EdgeS003G020082P04LogH1 q11EdgeS003G020082P04LogH2_exact hBridge32
theorem q11EdgeS003G020082P04LogH0_exact : hsum (q11EdgeS003G020082P04LogY ^ 2) 0 6 = q11EdgeS003G020082P04LogH0 := by
  have hBridge1 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hInt2 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361640657865 : Int) * (-361640657865 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1837382597687 * 1837382597687 := rfl
  have hBridge6 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04LogY ^ 2) = (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) := pow_two q11EdgeS003G020082P04LogY
  have hBridge8 : (q11EdgeS003G020082P04LogY ^ 2) = N3.frac (130783965421029986358225) (3375974810283028097749969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P04LogH0 = N3.frac (4887572915714398075215430325815216782114738572110713470463812046168817331731287590543998036958529067134108096720156648948164) (4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P04LogH1 = N3.frac (1463018991873789149773235158596353802423453985190535493084295035487488152424527471465325031004656171) (4286577991583545145012426643666418298356786002815743470132577152424724167417488255874594445757476193) := rfl
  have hInt19 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4286577991583545145012426643666418298356786002815743470132577152424724167417488255874594445757476193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130783965421029986358225 : Int) * (1463018991873789149773235158596353802423453985190535493084295035487488152424527471465325031004656171 : Int) * (4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339 : Int) = (63779808414510596923922694259533401666604568983947316862783784600510940361964098349209892779491472753368009280862187618825 : Int) * 3375974810283028097749969 * 4286577991583545145012426643666418298356786002815743470132577152424724167417488255874594445757476193 := rfl
  have hBridge23 : ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH1) = N3.frac (63779808414510596923922694259533401666604568983947316862783784600510940361964098349209892779491472753368009280862187618825) (4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339 + (63779808414510596923922694259533401666604568983947316862783784600510940361964098349209892779491472753368009280862187618825 : Int) * 1) * (4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339 : Int) = (4887572915714398075215430325815216782114738572110713470463812046168817331731287590543998036958529067134108096720156648948164 : Int) * 1 * 4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH1)) = N3.frac (4887572915714398075215430325815216782114738572110713470463812046168817331731287590543998036958529067134108096720156648948164) (4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4887572915714398075215430325815216782114738572110713470463812046168817331731287590543998036958529067134108096720156648948164 : Int) * 4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339 = (4887572915714398075215430325815216782114738572110713470463812046168817331731287590543998036958529067134108096720156648948164 : Int) * 4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P04LogY ^ 2) * q11EdgeS003G020082P04LogH1)) = q11EdgeS003G020082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P04LogY ^ 2) 0 5 q11EdgeS003G020082P04LogH1 q11EdgeS003G020082P04LogH0 q11EdgeS003G020082P04LogH1_exact hBridge32
theorem q11EdgeS003G020082P04LogP0_exact : (q11EdgeS003G020082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P04LogP0 := by
  have hBridge1 : q11EdgeS003G020082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082P04LogP1_exact : (q11EdgeS003G020082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P04LogP1 := by
  have hBridge1 : q11EdgeS003G020082P04LogP1 = N3.frac (130783965421029986358225) (3375974810283028097749969) := rfl
  have hBridge2 : q11EdgeS003G020082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hInt4 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361640657865 : Int) * (-361640657865 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1837382597687 * 1837382597687 := rfl
  have hBridge8 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P04LogY ^ 2) = (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) := pow_two q11EdgeS003G020082P04LogY
  have hBridge10 : (q11EdgeS003G020082P04LogY ^ 2) = N3.frac (130783965421029986358225) (3375974810283028097749969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (130783965421029986358225 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1 * 3375974810283028097749969 := rfl
  have hBridge15 : (q11EdgeS003G020082P04LogP0 * (q11EdgeS003G020082P04LogY ^ 2)) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130783965421029986358225 : Int) * 3375974810283028097749969 = (130783965421029986358225 : Int) * 3375974810283028097749969 := rfl
  have hBridge19 : (q11EdgeS003G020082P04LogP0 * (q11EdgeS003G020082P04LogY ^ 2)) = q11EdgeS003G020082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P04LogY ^ 2) 0 q11EdgeS003G020082P04LogP0 q11EdgeS003G020082P04LogP1 q11EdgeS003G020082P04LogP0_exact hBridge19
theorem q11EdgeS003G020082P04LogP2_exact : (q11EdgeS003G020082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P04LogP2 := by
  have hBridge1 : q11EdgeS003G020082P04LogP2 = N3.frac (17104445611249167176915401137057129598025150625) (11397205919665527557132330948677746007320439500961) := rfl
  have hBridge2 : q11EdgeS003G020082P04LogP1 = N3.frac (130783965421029986358225) (3375974810283028097749969) := rfl
  have hBridge3 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hInt4 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361640657865 : Int) * (-361640657865 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1837382597687 * 1837382597687 := rfl
  have hBridge8 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P04LogY ^ 2) = (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) := pow_two q11EdgeS003G020082P04LogY
  have hBridge10 : (q11EdgeS003G020082P04LogY ^ 2) = N3.frac (130783965421029986358225) (3375974810283028097749969) := hBridge9.trans hBridge8
  have hInt11 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11397205919665527557132330948677746007320439500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130783965421029986358225 : Int) * (130783965421029986358225 : Int) * (11397205919665527557132330948677746007320439500961 : Int) = (17104445611249167176915401137057129598025150625 : Int) * 3375974810283028097749969 * 3375974810283028097749969 := rfl
  have hBridge15 : (q11EdgeS003G020082P04LogP1 * (q11EdgeS003G020082P04LogY ^ 2)) = N3.frac (17104445611249167176915401137057129598025150625) (11397205919665527557132330948677746007320439500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11397205919665527557132330948677746007320439500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11397205919665527557132330948677746007320439500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17104445611249167176915401137057129598025150625 : Int) * 11397205919665527557132330948677746007320439500961 = (17104445611249167176915401137057129598025150625 : Int) * 11397205919665527557132330948677746007320439500961 := rfl
  have hBridge19 : (q11EdgeS003G020082P04LogP1 * (q11EdgeS003G020082P04LogY ^ 2)) = q11EdgeS003G020082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P04LogY ^ 2) 1 q11EdgeS003G020082P04LogP1 q11EdgeS003G020082P04LogP2 q11EdgeS003G020082P04LogP1_exact hBridge19
theorem q11EdgeS003G020082P04LogP3_exact : (q11EdgeS003G020082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P04LogP3 := by
  have hBridge1 : q11EdgeS003G020082P04LogP3 = N3.frac (2236987223367499188714090958367923616218652296638733170544200832640625) (38476680092399434169347205386681331770365323581323459348934724193313220209) := rfl
  have hBridge2 : q11EdgeS003G020082P04LogP2 = N3.frac (17104445611249167176915401137057129598025150625) (11397205919665527557132330948677746007320439500961) := rfl
  have hBridge3 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hInt4 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361640657865 : Int) * (-361640657865 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1837382597687 * 1837382597687 := rfl
  have hBridge8 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P04LogY ^ 2) = (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) := pow_two q11EdgeS003G020082P04LogY
  have hBridge10 : (q11EdgeS003G020082P04LogY ^ 2) = N3.frac (130783965421029986358225) (3375974810283028097749969) := hBridge9.trans hBridge8
  have hInt11 : (11397205919665527557132330948677746007320439500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38476680092399434169347205386681331770365323581323459348934724193313220209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17104445611249167176915401137057129598025150625 : Int) * (130783965421029986358225 : Int) * (38476680092399434169347205386681331770365323581323459348934724193313220209 : Int) = (2236987223367499188714090958367923616218652296638733170544200832640625 : Int) * 11397205919665527557132330948677746007320439500961 * 3375974810283028097749969 := rfl
  have hBridge15 : (q11EdgeS003G020082P04LogP2 * (q11EdgeS003G020082P04LogY ^ 2)) = N3.frac (2236987223367499188714090958367923616218652296638733170544200832640625) (38476680092399434169347205386681331770365323581323459348934724193313220209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38476680092399434169347205386681331770365323581323459348934724193313220209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38476680092399434169347205386681331770365323581323459348934724193313220209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2236987223367499188714090958367923616218652296638733170544200832640625 : Int) * 38476680092399434169347205386681331770365323581323459348934724193313220209 = (2236987223367499188714090958367923616218652296638733170544200832640625 : Int) * 38476680092399434169347205386681331770365323581323459348934724193313220209 := rfl
  have hBridge19 : (q11EdgeS003G020082P04LogP2 * (q11EdgeS003G020082P04LogY ^ 2)) = q11EdgeS003G020082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P04LogY ^ 2) 2 q11EdgeS003G020082P04LogP2 q11EdgeS003G020082P04LogP3 q11EdgeS003G020082P04LogP2_exact hBridge19
theorem q11EdgeS003G020082P04LogP4_exact : (q11EdgeS003G020082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P04LogP4 := by
  have hBridge1 : q11EdgeS003G020082P04LogP4 = N3.frac (292562059668180896172253871276134450427692350857727683433392185464413036544192030053937890625) (129896302775258943788255352838376312071417757661083135458562944012870429315681462299230134719923521) := rfl
  have hBridge2 : q11EdgeS003G020082P04LogP3 = N3.frac (2236987223367499188714090958367923616218652296638733170544200832640625) (38476680092399434169347205386681331770365323581323459348934724193313220209) := rfl
  have hBridge3 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hInt4 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361640657865 : Int) * (-361640657865 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1837382597687 * 1837382597687 := rfl
  have hBridge8 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P04LogY ^ 2) = (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) := pow_two q11EdgeS003G020082P04LogY
  have hBridge10 : (q11EdgeS003G020082P04LogY ^ 2) = N3.frac (130783965421029986358225) (3375974810283028097749969) := hBridge9.trans hBridge8
  have hInt11 : (38476680092399434169347205386681331770365323581323459348934724193313220209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129896302775258943788255352838376312071417757661083135458562944012870429315681462299230134719923521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2236987223367499188714090958367923616218652296638733170544200832640625 : Int) * (130783965421029986358225 : Int) * (129896302775258943788255352838376312071417757661083135458562944012870429315681462299230134719923521 : Int) = (292562059668180896172253871276134450427692350857727683433392185464413036544192030053937890625 : Int) * 38476680092399434169347205386681331770365323581323459348934724193313220209 * 3375974810283028097749969 := rfl
  have hBridge15 : (q11EdgeS003G020082P04LogP3 * (q11EdgeS003G020082P04LogY ^ 2)) = N3.frac (292562059668180896172253871276134450427692350857727683433392185464413036544192030053937890625) (129896302775258943788255352838376312071417757661083135458562944012870429315681462299230134719923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129896302775258943788255352838376312071417757661083135458562944012870429315681462299230134719923521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129896302775258943788255352838376312071417757661083135458562944012870429315681462299230134719923521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292562059668180896172253871276134450427692350857727683433392185464413036544192030053937890625 : Int) * 129896302775258943788255352838376312071417757661083135458562944012870429315681462299230134719923521 = (292562059668180896172253871276134450427692350857727683433392185464413036544192030053937890625 : Int) * 129896302775258943788255352838376312071417757661083135458562944012870429315681462299230134719923521 := rfl
  have hBridge19 : (q11EdgeS003G020082P04LogP3 * (q11EdgeS003G020082P04LogY ^ 2)) = q11EdgeS003G020082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P04LogY ^ 2) 3 q11EdgeS003G020082P04LogP3 q11EdgeS003G020082P04LogP4 q11EdgeS003G020082P04LogP3_exact hBridge19
theorem q11EdgeS003G020082P04LogP5_exact : (q11EdgeS003G020082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P04LogP5 := by
  have hBridge1 : q11EdgeS003G020082P04LogP5 = N3.frac (38262426295148681929689095457598075843171884280927045328080110348834346493457471324261180010638067425785182119140625) (438526646118171588935591602868698489131648545738796923054638932869846035579029408381344376743548872216430917039935860120849) := rfl
  have hBridge2 : q11EdgeS003G020082P04LogP4 = N3.frac (292562059668180896172253871276134450427692350857727683433392185464413036544192030053937890625) (129896302775258943788255352838376312071417757661083135458562944012870429315681462299230134719923521) := rfl
  have hBridge3 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hInt4 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361640657865 : Int) * (-361640657865 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1837382597687 * 1837382597687 := rfl
  have hBridge8 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P04LogY ^ 2) = (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) := pow_two q11EdgeS003G020082P04LogY
  have hBridge10 : (q11EdgeS003G020082P04LogY ^ 2) = N3.frac (130783965421029986358225) (3375974810283028097749969) := hBridge9.trans hBridge8
  have hInt11 : (129896302775258943788255352838376312071417757661083135458562944012870429315681462299230134719923521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (438526646118171588935591602868698489131648545738796923054638932869846035579029408381344376743548872216430917039935860120849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (292562059668180896172253871276134450427692350857727683433392185464413036544192030053937890625 : Int) * (130783965421029986358225 : Int) * (438526646118171588935591602868698489131648545738796923054638932869846035579029408381344376743548872216430917039935860120849 : Int) = (38262426295148681929689095457598075843171884280927045328080110348834346493457471324261180010638067425785182119140625 : Int) * 129896302775258943788255352838376312071417757661083135458562944012870429315681462299230134719923521 * 3375974810283028097749969 := rfl
  have hBridge15 : (q11EdgeS003G020082P04LogP4 * (q11EdgeS003G020082P04LogY ^ 2)) = N3.frac (38262426295148681929689095457598075843171884280927045328080110348834346493457471324261180010638067425785182119140625) (438526646118171588935591602868698489131648545738796923054638932869846035579029408381344376743548872216430917039935860120849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (438526646118171588935591602868698489131648545738796923054638932869846035579029408381344376743548872216430917039935860120849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (438526646118171588935591602868698489131648545738796923054638932869846035579029408381344376743548872216430917039935860120849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38262426295148681929689095457598075843171884280927045328080110348834346493457471324261180010638067425785182119140625 : Int) * 438526646118171588935591602868698489131648545738796923054638932869846035579029408381344376743548872216430917039935860120849 = (38262426295148681929689095457598075843171884280927045328080110348834346493457471324261180010638067425785182119140625 : Int) * 438526646118171588935591602868698489131648545738796923054638932869846035579029408381344376743548872216430917039935860120849 := rfl
  have hBridge19 : (q11EdgeS003G020082P04LogP4 * (q11EdgeS003G020082P04LogY ^ 2)) = q11EdgeS003G020082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P04LogY ^ 2) 4 q11EdgeS003G020082P04LogP4 q11EdgeS003G020082P04LogP5 q11EdgeS003G020082P04LogP4_exact hBridge19
theorem q11EdgeS003G020082P04LogP6_exact : (q11EdgeS003G020082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P04LogP6 := by
  have hBridge1 : q11EdgeS003G020082P04LogP6 = N3.frac (5004111837509433708367630201563255164268794888956480217053624877096114042297892208831409833237877383237415944444526300309249540410400390625) (1480454910932846929967731895930755612105048437244851859506811771414670898471794824923014037839747678232305799243918446512732177727275739573326003681) := rfl
  have hBridge2 : q11EdgeS003G020082P04LogP5 = N3.frac (38262426295148681929689095457598075843171884280927045328080110348834346493457471324261180010638067425785182119140625) (438526646118171588935591602868698489131648545738796923054638932869846035579029408381344376743548872216430917039935860120849) := rfl
  have hBridge3 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hInt4 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361640657865 : Int) * (-361640657865 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1837382597687 * 1837382597687 := rfl
  have hBridge8 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P04LogY ^ 2) = (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) := pow_two q11EdgeS003G020082P04LogY
  have hBridge10 : (q11EdgeS003G020082P04LogY ^ 2) = N3.frac (130783965421029986358225) (3375974810283028097749969) := hBridge9.trans hBridge8
  have hInt11 : (438526646118171588935591602868698489131648545738796923054638932869846035579029408381344376743548872216430917039935860120849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1480454910932846929967731895930755612105048437244851859506811771414670898471794824923014037839747678232305799243918446512732177727275739573326003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38262426295148681929689095457598075843171884280927045328080110348834346493457471324261180010638067425785182119140625 : Int) * (130783965421029986358225 : Int) * (1480454910932846929967731895930755612105048437244851859506811771414670898471794824923014037839747678232305799243918446512732177727275739573326003681 : Int) = (5004111837509433708367630201563255164268794888956480217053624877096114042297892208831409833237877383237415944444526300309249540410400390625 : Int) * 438526646118171588935591602868698489131648545738796923054638932869846035579029408381344376743548872216430917039935860120849 * 3375974810283028097749969 := rfl
  have hBridge15 : (q11EdgeS003G020082P04LogP5 * (q11EdgeS003G020082P04LogY ^ 2)) = N3.frac (5004111837509433708367630201563255164268794888956480217053624877096114042297892208831409833237877383237415944444526300309249540410400390625) (1480454910932846929967731895930755612105048437244851859506811771414670898471794824923014037839747678232305799243918446512732177727275739573326003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1480454910932846929967731895930755612105048437244851859506811771414670898471794824923014037839747678232305799243918446512732177727275739573326003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1480454910932846929967731895930755612105048437244851859506811771414670898471794824923014037839747678232305799243918446512732177727275739573326003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5004111837509433708367630201563255164268794888956480217053624877096114042297892208831409833237877383237415944444526300309249540410400390625 : Int) * 1480454910932846929967731895930755612105048437244851859506811771414670898471794824923014037839747678232305799243918446512732177727275739573326003681 = (5004111837509433708367630201563255164268794888956480217053624877096114042297892208831409833237877383237415944444526300309249540410400390625 : Int) * 1480454910932846929967731895930755612105048437244851859506811771414670898471794824923014037839747678232305799243918446512732177727275739573326003681 := rfl
  have hBridge19 : (q11EdgeS003G020082P04LogP5 * (q11EdgeS003G020082P04LogY ^ 2)) = q11EdgeS003G020082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P04LogY ^ 2) 5 q11EdgeS003G020082P04LogP5 q11EdgeS003G020082P04LogP6 q11EdgeS003G020082P04LogP5_exact hBridge19
def q11EdgeS003G020082P04LogPositive : QI := ⟨((1085703901585 : Rat) / 1099511627776), ((1085703904631 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G020082P04LogPositive_exact : logPos q11EdgeS003G020082P04LogArgument q11EdgeS003G020082P04LogK = q11EdgeS003G020082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082P04LogArgument q11EdgeS003G020082P04LogK q11EdgeS003G020082P04LogDown q11EdgeS003G020082P04LogUp q11EdgeS003G020082P04LogY q11EdgeS003G020082P04LogH0 q11EdgeS003G020082P04LogP6 q11EdgeS003G020082P04LogPositive
    q11EdgeS003G020082P04LogDown_exact q11EdgeS003G020082P04LogUp_exact q11EdgeS003G020082P04LogY_exact q11EdgeS003G020082P04LogH0_exact q11EdgeS003G020082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P04LogDown = N3.frac (737870969911) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082P04LogUp = N3.frac (92233871239) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G020082P04LogY = N3.frac (-361640657865) (1837382597687) := rfl
  have hBridge7 : q11EdgeS003G020082P04LogH0 = N3.frac (4887572915714398075215430325815216782114738572110713470463812046168817331731287590543998036958529067134108096720156648948164) (4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339) := rfl
  have hBridge8 : q11EdgeS003G020082P04LogP6 = N3.frac (5004111837509433708367630201563255164268794888956480217053624877096114042297892208831409833237877383237415944444526300309249540410400390625) (1480454910932846929967731895930755612105048437244851859506811771414670898471794824923014037839747678232305799243918446512732177727275739573326003681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (737870969911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737870969910 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1837382597687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1837382597686 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-361640657865 : Int) * 1 < (0 : Int) * 1837382597687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361640657864 rfl
  have hBridge16 : q11EdgeS003G020082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G020082P04LogY) = N3.frac (361640657865) (1837382597687) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-361640657865) (1837382597687))
  have hInt18 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8863153510195312777386054112699366422556285960836931775663246556634676505963292475092694309354309983174915655980786377275812259046638893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-361640657865 : Int) * (4887572915714398075215430325815216782114738572110713470463812046168817331731287590543998036958529067134108096720156648948164 : Int) * (8863153510195312777386054112699366422556285960836931775663246556634676505963292475092694309354309983174915655980786377275812259046638893 : Int) = (-1767545084602111116373397974626886289511562423130609161073050235052202852696316783647842203312951035561103602277900499331467889243909860 : Int) * 1837382597687 * 4823793107299887478291507631555683380448134003126766153601028261568306391369323492194788144179037594380740087439294461329339 := rfl
  have hBridge22 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogH0) = N3.frac (-1767545084602111116373397974626886289511562423130609161073050235052202852696316783647842203312951035561103602277900499331467889243909860) (8863153510195312777386054112699366422556285960836931775663246556634676505963292475092694309354309983174915655980786377275812259046638893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8863153510195312777386054112699366422556285960836931775663246556634676505963292475092694309354309983174915655980786377275812259046638893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8863153510195312777386054112699366422556285960836931775663246556634676505963292475092694309354309983174915655980786377275812259046638893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1767545084602111116373397974626886289511562423130609161073050235052202852696316783647842203312951035561103602277900499331467889243909860 : Int) * (8863153510195312777386054112699366422556285960836931775663246556634676505963292475092694309354309983174915655980786377275812259046638893 : Int) = (-3535090169204222232746795949253772579023124846261218322146100470104405705392633567295684406625902071122207204555800998662935778487819720 : Int) * 1 * 8863153510195312777386054112699366422556285960836931775663246556634676505963292475092694309354309983174915655980786377275812259046638893 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogH0)) = N3.frac (-3535090169204222232746795949253772579023124846261218322146100470104405705392633567295684406625902071122207204555800998662935778487819720) (8863153510195312777386054112699366422556285960836931775663246556634676505963292475092694309354309983174915655980786377275812259046638893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1480454910932846929967731895930755612105048437244851859506811771414670898471794824923014037839747678232305799243918446512732177727275739573326003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2720162090008270508598454198032817291246327639951905710888118179233238066296308613918330902635562502851101053658545595790341415032254462210971837657902304085847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (361640657865 : Int) * (5004111837509433708367630201563255164268794888956480217053624877096114042297892208831409833237877383237415944444526300309249540410400390625 : Int) * (2720162090008270508598454198032817291246327639951905710888118179233238066296308613918330902635562502851101053658545595790341415032254462210971837657902304085847 : Int) = (1809690296946945589437676341364378149017025625332971129050130892535968453091674174704649014967575919910183825631558783242131556738466099353677978515625 : Int) * 1837382597687 * 1480454910932846929967731895930755612105048437244851859506811771414670898471794824923014037839747678232305799243918446512732177727275739573326003681 := rfl
  have hBridge32 : ((-q11EdgeS003G020082P04LogY) * q11EdgeS003G020082P04LogP6) = N3.frac (1809690296946945589437676341364378149017025625332971129050130892535968453091674174704649014967575919910183825631558783242131556738466099353677978515625) (2720162090008270508598454198032817291246327639951905710888118179233238066296308613918330902635562502851101053658545595790341415032254462210971837657902304085847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1837382597687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-361640657865 : Int) * (-361640657865 : Int) * (3375974810283028097749969 : Int) = (130783965421029986358225 : Int) * 1837382597687 * 1837382597687 := rfl
  have hBridge37 : (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) = N3.frac (130783965421029986358225) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G020082P04LogY ^ 2) = (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogY) := pow_two q11EdgeS003G020082P04LogY
  have hBridge39 : (q11EdgeS003G020082P04LogY ^ 2) = N3.frac (130783965421029986358225) (3375974810283028097749969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3375974810283028097749969 - (130783965421029986358225 : Int) * 1) * (3375974810283028097749969 : Int) = (3245190844861998111391744 : Int) * 1 * 3375974810283028097749969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G020082P04LogY ^ 2)) = N3.frac (3245190844861998111391744) (3375974810283028097749969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2720162090008270508598454198032817291246327639951905710888118179233238066296308613918330902635562502851101053658545595790341415032254462210971837657902304085847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3375974810283028097749969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2614784057081119205786627193061765710057786511292672769517288600909552450502341514962149335093637400114873419271819607231275770360357216036934261479372511772672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3245190844861998111391744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1809690296946945589437676341364378149017025625332971129050130892535968453091674174704649014967575919910183825631558783242131556738466099353677978515625 : Int) * 3375974810283028097749969 * (2614784057081119205786627193061765710057786511292672769517288600909552450502341514962149335093637400114873419271819607231275770360357216036934261479372511772672 : Int) = (1809690296946945589437676341364378149017025625332971129050130892535968453091674174704649014967575919910183825631558783242131556738466099353677978515625 : Int) * 2720162090008270508598454198032817291246327639951905710888118179233238066296308613918330902635562502851101053658545595790341415032254462210971837657902304085847 * (3245190844861998111391744 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G020082P04LogY) * q11EdgeS003G020082P04LogP6) / ((1 : Rat) - (q11EdgeS003G020082P04LogY ^ 2))) = N3.frac (1809690296946945589437676341364378149017025625332971129050130892535968453091674174704649014967575919910183825631558783242131556738466099353677978515625) (2614784057081119205786627193061765710057786511292672769517288600909552450502341514962149335093637400114873419271819607231275770360357216036934261479372511772672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2614784057081119205786627193061765710057786511292672769517288600909552450502341514962149335093637400114873419271819607231275770360357216036934261479372511772672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1307392028540559602893313596530882855028893255646336384758644300454776225251170757481074667546818700057436709635909803615637885180178608018467130739686255886336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1809690296946945589437676341364378149017025625332971129050130892535968453091674174704649014967575919910183825631558783242131556738466099353677978515625 : Int) * (1307392028540559602893313596530882855028893255646336384758644300454776225251170757481074667546818700057436709635909803615637885180178608018467130739686255886336 : Int) = (1809690296946945589437676341364378149017025625332971129050130892535968453091674174704649014967575919910183825631558783242131556738466099353677978515625 : Int) * 1 * 2614784057081119205786627193061765710057786511292672769517288600909552450502341514962149335093637400114873419271819607231275770360357216036934261479372511772672 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G020082P04LogY) * q11EdgeS003G020082P04LogP6) / ((1 : Rat) - (q11EdgeS003G020082P04LogY ^ 2)))) = N3.frac (1809690296946945589437676341364378149017025625332971129050130892535968453091674174704649014967575919910183825631558783242131556738466099353677978515625) (1307392028540559602893313596530882855028893255646336384758644300454776225251170757481074667546818700057436709635909803615637885180178608018467130739686255886336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G020082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G020082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G020082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G020082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((92233871239 : Int) * 1099511627776 - (737870969911 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G020082P04LogUp - q11EdgeS003G020082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (737870969911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (737870969911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (737870969911 : Int) = (1 : Int) * 1099511627776 * (737870969911 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G020082P04LogUp - q11EdgeS003G020082P04LogDown) / q11EdgeS003G020082P04LogDown) = N3.frac (1) (737870969911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8863153510195312777386054112699366422556285960836931775663246556634676505963292475092694309354309983174915655980786377275812259046638893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1307392028540559602893313596530882855028893255646336384758644300454776225251170757481074667546818700057436709635909803615637885180178608018467130739686255886336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3535090169204222232746795949253772579023124846261218322146100470104405705392633567295684406625902071122207204555800998662935778487819720 : Int) * 1307392028540559602893313596530882855028893255646336384758644300454776225251170757481074667546818700057436709635909803615637885180178608018467130739686255886336 - (1809690296946945589437676341364378149017025625332971129050130892535968453091674174704649014967575919910183825631558783242131556738466099353677978515625 : Int) * 8863153510195312777386054112699366422556285960836931775663246556634676505963292475092694309354309983174915655980786377275812259046638893) * (14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696 : Int) = (-5736021146338190169068751226790095099912397574408189408315051570506037768314926759519248838787815922441728962243476146634348827958225421151963007268698447867715 : Int) * 8863153510195312777386054112699366422556285960836931775663246556634676505963292475092694309354309983174915655980786377275812259046638893 * 1307392028540559602893313596530882855028893255646336384758644300454776225251170757481074667546818700057436709635909803615637885180178608018467130739686255886336 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P04LogY) * q11EdgeS003G020082P04LogP6) / ((1 : Rat) - (q11EdgeS003G020082P04LogY ^ 2))))) = N3.frac (-5736021146338190169068751226790095099912397574408189408315051570506037768314926759519248838787815922441728962243476146634348827958225421151963007268698447867715) (14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G020082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6857544095013692680276131421012740805300629526190614811108153965474385489350737730165396377093794679942991164205078048597343796244604438878602236812853248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5736021146338190169068751226790095099912397574408189408315051570506037768314926759519248838787815922441728962243476146634348827958225421151963007268698447867715 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696) * (6857544095013692680276131421012740805300629526190614811108153965474385489350737730165396377093794679942991164205078048597343796244604438878602236812853248000000000000000000000 : Int) = (6771426687235551583254183301302988486673899132537486778378764790736081368508237366536080897629189283856407550841582259595302328654499525488922210687712025103657366970847263457 : Int) * 14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P04LogY) * q11EdgeS003G020082P04LogP6) / ((1 : Rat) - (q11EdgeS003G020082P04LogY ^ 2))))) + ((q11EdgeS003G020082P04LogK : Rat) * L2.lo)) = N3.frac (6771426687235551583254183301302988486673899132537486778378764790736081368508237366536080897629189283856407550841582259595302328654499525488922210687712025103657366970847263457) (6857544095013692680276131421012740805300629526190614811108153965474385489350737730165396377093794679942991164205078048597343796244604438878602236812853248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8863153510195312777386054112699366422556285960836931775663246556634676505963292475092694309354309983174915655980786377275812259046638893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1307392028540559602893313596530882855028893255646336384758644300454776225251170757481074667546818700057436709635909803615637885180178608018467130739686255886336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3535090169204222232746795949253772579023124846261218322146100470104405705392633567295684406625902071122207204555800998662935778487819720 : Int) * 1307392028540559602893313596530882855028893255646336384758644300454776225251170757481074667546818700057436709635909803615637885180178608018467130739686255886336 + (1809690296946945589437676341364378149017025625332971129050130892535968453091674174704649014967575919910183825631558783242131556738466099353677978515625 : Int) * 8863153510195312777386054112699366422556285960836931775663246556634676505963292475092694309354309983174915655980786377275812259046638893) * (14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696 : Int) = (-5736021106525003636235948259161215589896078296033625650989686731403158132523620791502416995285537593155058724219431982740055596631331172905708821487782920523965 : Int) * 8863153510195312777386054112699366422556285960836931775663246556634676505963292475092694309354309983174915655980786377275812259046638893 * 1307392028540559602893313596530882855028893255646336384758644300454776225251170757481074667546818700057436709635909803615637885180178608018467130739686255886336 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P04LogY) * q11EdgeS003G020082P04LogP6) / ((1 : Rat) - (q11EdgeS003G020082P04LogY ^ 2))))) = N3.frac (-5736021106525003636235948259161215589896078296033625650989686731403158132523620791502416995285537593155058724219431982740055596631331172905708821487782920523965) (14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (737870969911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5736021106525003636235948259161215589896078296033625650989686731403158132523620791502416995285537593155058724219431982740055596631331172905708821487782920523965 : Int) * 737870969911 + (1 : Int) * 14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696) * (14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696 : Int) = (-5736021106505513355549501426034117206136446896576448171350125229315244223956616351227139227525150512641931265273188105369177714112413064118794930065494719140029 : Int) * 14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696 * 737870969911 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P04LogY) * q11EdgeS003G020082P04LogP6) / ((1 : Rat) - (q11EdgeS003G020082P04LogY ^ 2))))) + ((q11EdgeS003G020082P04LogUp - q11EdgeS003G020082P04LogDown) / q11EdgeS003G020082P04LogDown)) = N3.frac (-5736021106505513355549501426034117206136446896576448171350125229315244223956616351227139227525150512641931265273188105369177714112413064118794930065494719140029) (14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G020082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6857544095013692680276131421012740805300629526190614811108153965474385489350737730165396377093794679942991164205078048597343796244604438878602236812853248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5736021106505513355549501426034117206136446896576448171350125229315244223956616351227139227525150512641931265273188105369177714112413064118794930065494719140029 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696) * (6857544095013692680276131421012740805300629526190614811108153965474385489350737730165396377093794679942991164205078048597343796244604438878602236812853248000000000000000000000 : Int) = (6771426706229251998649925920523660238191959615018213335049698510759719590641397281936640651151199689618308137759611116190548987674829178615024710972463754164828076998672188703 : Int) * 14381312313946155631826449561839711405317825812109700232345087305002538477762878332291821343015005700631803805995007839772016736981964688203138438136548814749696 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P04LogY) * q11EdgeS003G020082P04LogP6) / ((1 : Rat) - (q11EdgeS003G020082P04LogY ^ 2))))) + ((q11EdgeS003G020082P04LogUp - q11EdgeS003G020082P04LogDown) / q11EdgeS003G020082P04LogDown)) + ((q11EdgeS003G020082P04LogK : Rat) * L2.hi)) = N3.frac (6771426706229251998649925920523660238191959615018213335049698510759719590641397281936640651151199689618308137759611116190548987674829178615024710972463754164828076998672188703) (6857544095013692680276131421012740805300629526190614811108153965474385489350737730165396377093794679942991164205078048597343796244604438878602236812853248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6857544095013692680276131421012740805300629526190614811108153965474385489350737730165396377093794679942991164205078048597343796244604438878602236812853248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1085703901585 : Int) * 6857544095013692680276131421012740805300629526190614811108153965474385489350737730165396377093794679942991164205078048597343796244604438878602236812853248000000000000000000000 ≤ (6771426687235551583254183301302988486673899132537486778378764790736081368508237366536080897629189283856407550841582259595302328654499525488922210687712025103657366970847263457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 664475867069205833383388446977393867326010205303279612035119535672349606036064419132321237152532520850956523460662131389790881436351450063786293212088609090452981481190981632 rfl
  have hInt115 : (6771426687235551583254183301302988486673899132537486778378764790736081368508237366536080897629189283856407550841582259595302328654499525488922210687712025103657366970847263457 : Int) * 1099511627776 < ((1085703901585 : Int)+1) * 6857544095013692680276131421012740805300629526190614811108153965474385489350737730165396377093794679942991164205078048597343796244604438878602236812853248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6193068227944486846892742974035346937974619320887335199073034429802035883314673311033075139941262159092034640744415917207552914808252988814815943600764638909547018518809018367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P04LogY) * q11EdgeS003G020082P04LogP6) / ((1 : Rat) - (q11EdgeS003G020082P04LogY ^ 2))))) + ((q11EdgeS003G020082P04LogK : Rat) * L2.lo))) = N3.frac (1085703901585) 1099511627776 := root129_rdn_cert (1085703901585 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6857544095013692680276131421012740805300629526190614811108153965474385489350737730165396377093794679942991164205078048597343796244604438878602236812853248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1085703904631 : Int)-1) * 6857544095013692680276131421012740805300629526190614811108153965474385489350737730165396377093794679942991164205078048597343796244604438878602236812853248000000000000000000000 < (6771426706229251998649925920523660238191959615018213335049698510759719590641397281936640651151199689618308137759611116190548987674829178615024710972463754164828076998672188703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3237167771835332872221753522985321881712689827291025876703801481529864141623581722039363269825295900174540715377731396146221701418242147430852330152280107997922791456168214527 rfl
  have hInt119 : (6771426706229251998649925920523660238191959615018213335049698510759719590641397281936640651151199689618308137759611116190548987674829178615024710972463754164828076998672188703 : Int) * 1099511627776 ≤ (1085703904631 : Int) * 6857544095013692680276131421012740805300629526190614811108153965474385489350737730165396377093794679942991164205078048597343796244604438878602236812853248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3620376323178359808054377898027418923587939698899588934404352483944521347727156008126033107268498779768450448827346652451122094826362291447749906660573140002077208543831785472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P04LogY) * q11EdgeS003G020082P04LogP6) / ((1 : Rat) - (q11EdgeS003G020082P04LogY ^ 2))))) + ((q11EdgeS003G020082P04LogUp - q11EdgeS003G020082P04LogDown) / q11EdgeS003G020082P04LogDown)) + ((q11EdgeS003G020082P04LogK : Rat) * L2.hi))) = N3.frac (1085703904631) 1099511627776 := root129_rup_cert (1085703904631 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G020082P04LogPositive.lo = N3.frac (1085703901585) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G020082P04LogPositive.hi = N3.frac (1085703904631) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1085703901585 : Int) * 1099511627776 = (1085703901585 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P04LogY) * q11EdgeS003G020082P04LogP6) / ((1 : Rat) - (q11EdgeS003G020082P04LogY ^ 2))))) + ((q11EdgeS003G020082P04LogK : Rat) * L2.lo))) = q11EdgeS003G020082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1085703904631 : Int) * 1099511627776 = (1085703904631 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G020082P04LogY * q11EdgeS003G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P04LogY) * q11EdgeS003G020082P04LogP6) / ((1 : Rat) - (q11EdgeS003G020082P04LogY ^ 2))))) + ((q11EdgeS003G020082P04LogUp - q11EdgeS003G020082P04LogDown) / q11EdgeS003G020082P04LogDown)) + ((q11EdgeS003G020082P04LogK : Rat) * L2.hi))) = q11EdgeS003G020082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G020082P04LogValue : QI := ⟨((1085703901585 : Rat) / 1099511627776), ((1085703904631 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G020082P04LogValue_exact : logI q11EdgeS003G020082P04LogArgument = q11EdgeS003G020082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082P04LogArgument q11EdgeS003G020082P04LogK q11EdgeS003G020082P04LogPositive q11EdgeS003G020082P04LogValue q11EdgeS003G020082P04LogK_exact q11EdgeS003G020082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P04LogArgument = N3.frac (4354122925028036355562274009517367048834361) (1622034535864611819557033574258384025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt7 : (0 : Int) * 1622034535864611819557033574258384025000000 < (4354122925028036355562274009517367048834361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4354122925028036355562274009517367048834360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P04LogPositive.lo = N3.frac (1085703901585) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G020082P04LogPositive.hi = N3.frac (1085703904631) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G020082P04LogValue.lo = N3.frac (1085703901585) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G020082P04LogValue.hi = N3.frac (1085703904631) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1085703901585 : Int) * 1099511627776 = (1085703901585 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G020082P04LogPositive.lo = q11EdgeS003G020082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1085703904631 : Int) * 1099511627776 = (1085703904631 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G020082P04LogPositive.hi = q11EdgeS003G020082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082P04AtanMagnitude : Rat := ((2049263204888678943019 : Rat) / 393247049725000000000)
def q11EdgeS003G020082P04AtanReduced : Rat := ((393247049725000000000 : Rat) / 2049263204888678943019)
def q11EdgeS003G020082P04AtanRatio : Rat := ((-476275005988678943019 : Rat) / 8590299869279715772076)
def q11EdgeS003G020082P04AtanDown : Rat := ((-30480304243 : Rat) / 549755813888)
def q11EdgeS003G020082P04AtanUp : Rat := ((-60960608485 : Rat) / 1099511627776)
def q11EdgeS003G020082P04AtanIndex : Nat := 1
theorem q11EdgeS003G020082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082P04AtanArgument = q11EdgeS003G020082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082P04AtanArgument = N3.frac (2049263204888678943019) (393247049725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (0 : Int) * 393247049725000000000 ≤ (2049263204888678943019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2049263204888678943019 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082P04AtanMagnitude = N3.frac (2049263204888678943019) (393247049725000000000) := rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2049263204888678943019 : Int) * 393247049725000000000 = (2049263204888678943019 : Int) * 393247049725000000000 := rfl
  have hBridge11 : q11EdgeS003G020082P04AtanArgument = q11EdgeS003G020082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082P04AtanMagnitude = q11EdgeS003G020082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G020082P04AtanMagnitude = N3.frac (2049263204888678943019) (393247049725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (1 : Int) * 393247049725000000000 < (2049263204888678943019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1656016155163678943018 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2049263204888678943019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2049263204888678943019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 393247049725000000000 * (2049263204888678943019 : Int) = (393247049725000000000 : Int) * 1 * (2049263204888678943019 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082P04AtanMagnitude) = N3.frac (393247049725000000000) (2049263204888678943019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082P04AtanReduced = N3.frac (393247049725000000000) (2049263204888678943019) := rfl
  have hInt14 : (2049263204888678943019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2049263204888678943019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (393247049725000000000 : Int) * 2049263204888678943019 = (393247049725000000000 : Int) * 2049263204888678943019 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082P04AtanMagnitude) = q11EdgeS003G020082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082P04AtanIndex_exact : atIdx q11EdgeS003G020082P04AtanReduced = q11EdgeS003G020082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G020082P04AtanReduced = N3.frac (393247049725000000000) (2049263204888678943019) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2049263204888678943019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2049263204888678943018 rfl
  have hInt12 : (1 : Int) * 2049263204888678943019 ≤ (393247049725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1096713192911321056981 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G020082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2049263204888678943019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2049263204888678943018 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (393247049725000000000 : Int) * 8 < (3 : Int) * 2049263204888678943019 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3001813216866036829056 rfl
  have hBridge25 : q11EdgeS003G020082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G020082P04AtanIndex]
theorem q11EdgeS003G020082P04AtanRatio_exact : (q11EdgeS003G020082P04AtanReduced - (q11EdgeS003G020082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082P04AtanReduced * ((q11EdgeS003G020082P04AtanIndex : Rat) / 4)) = q11EdgeS003G020082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G020082P04AtanReduced = N3.frac (393247049725000000000) (2049263204888678943019) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G020082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G020082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G020082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2049263204888678943019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8197052819554715772076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((393247049725000000000 : Int) * 4 - (1 : Int) * 2049263204888678943019) * (8197052819554715772076 : Int) = (-476275005988678943019 : Int) * 2049263204888678943019 * 4 := rfl
  have hBridge16 : (q11EdgeS003G020082P04AtanReduced - ((q11EdgeS003G020082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-476275005988678943019) (8197052819554715772076) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2049263204888678943019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2049263204888678943019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393247049725000000000 : Int) * (1 : Int) * (2049263204888678943019 : Int) = (98311762431250000000 : Int) * 2049263204888678943019 * 4 := rfl
  have hBridge22 : (q11EdgeS003G020082P04AtanReduced * ((q11EdgeS003G020082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (98311762431250000000) (2049263204888678943019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2049263204888678943019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2049263204888678943019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2049263204888678943019 + (98311762431250000000 : Int) * 1) * (2049263204888678943019 : Int) = (2147574967319928943019 : Int) * 1 * 2049263204888678943019 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082P04AtanReduced * ((q11EdgeS003G020082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2147574967319928943019) (2049263204888678943019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8197052819554715772076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2049263204888678943019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8590299869279715772076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2147574967319928943019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-476275005988678943019 : Int) * 2049263204888678943019 * (8590299869279715772076 : Int) = (-476275005988678943019 : Int) * 8197052819554715772076 * (2147574967319928943019 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082P04AtanReduced - ((q11EdgeS003G020082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P04AtanReduced * ((q11EdgeS003G020082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-476275005988678943019) (8590299869279715772076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082P04AtanRatio = N3.frac (-476275005988678943019) (8590299869279715772076) := rfl
  have hInt35 : (8590299869279715772076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8590299869279715772076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-476275005988678943019 : Int) * 8590299869279715772076 = (-476275005988678943019 : Int) * 8590299869279715772076 := rfl
  have hBridge38 : ((q11EdgeS003G020082P04AtanReduced - ((q11EdgeS003G020082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P04AtanReduced * ((q11EdgeS003G020082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082P04AtanDown_exact : rdn q11EdgeS003G020082P04AtanRatio = q11EdgeS003G020082P04AtanDown := by
  have hBridge1 : q11EdgeS003G020082P04AtanRatio = N3.frac (-476275005988678943019) (8590299869279715772076) := rfl
  have hInt2 : 0 < (8590299869279715772076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-60960608486 : Int) * 8590299869279715772076 ≤ (-476275005988678943019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4861199136208405741192 rfl
  have hInt4 : (-476275005988678943019 : Int) * 1099511627776 < ((-60960608486 : Int)+1) * 8590299869279715772076 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3729100733071310030883 rfl
  have hBridge5 : (rdn q11EdgeS003G020082P04AtanRatio) = N3.frac (-60960608486) 1099511627776 := root129_rdn_cert (-60960608486 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-60960608486 : Int) * 549755813888 = (-30480304243 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082P04AtanRatio) = q11EdgeS003G020082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082P04AtanUp_exact : rup q11EdgeS003G020082P04AtanRatio = q11EdgeS003G020082P04AtanUp := by
  have hBridge1 : q11EdgeS003G020082P04AtanRatio = N3.frac (-476275005988678943019) (8590299869279715772076) := rfl
  have hInt2 : 0 < (8590299869279715772076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-60960608485 : Int)-1) * 8590299869279715772076 < (-476275005988678943019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4861199136208405741191 rfl
  have hInt4 : (-476275005988678943019 : Int) * 1099511627776 ≤ (-60960608485 : Int) * 8590299869279715772076 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3729100733071310030884 rfl
  have hBridge5 : (rup q11EdgeS003G020082P04AtanRatio) = N3.frac (-60960608485) 1099511627776 := root129_rup_cert (-60960608485 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P04AtanUp = N3.frac (-60960608485) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-60960608485 : Int) * 1099511627776 = (-60960608485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082P04AtanRatio) = q11EdgeS003G020082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082P04AtanH0 : Rat := ((8728852151679373232604558688768011961431566443468461448720690657503995243325219819457340897814400430054173183508007701677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G020082P04AtanH1 : Rat := ((9619237462535185803819412764221928450727030341870689172882435397381951137637042984557331051379867 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G020082P04AtanH2 : Rat := ((19089733913620706314135612938505040838781816483284864124723040868614911837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G020082P04AtanH3 : Rat := ((9021475096553943705330272768871057766646671818415 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G020082P04AtanH4 : Rat := ((3316184563419517636214543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G020082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P04AtanP1 : Rat := ((929048946745843803049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G020082P04AtanP2 : Rat := ((863131945449561714762893051254595501696401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G020082P04AtanP3 : Rat := ((801891824822606419989601548527791849160765750766757852836126649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G020082P04AtanP4 : Rat := ((744996755255545179723767921693280223158348205151084761567532938702944124468776352801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G020082P04AtanP5 : Rat := ((692138450799235423076708053488767796619495140444688895953846094717533007581388327566234969574537583490249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G020082P04AtanP6 : Rat := ((643030498717329701795824615772459775353633009117824611607465518135417848076260322735802963294864662528810751473503669167969201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G020082P04AtanH6_exact : hsum (-q11EdgeS003G020082P04AtanDown ^ 2) 6 0 = q11EdgeS003G020082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30480304243 : Int) * (-30480304243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (929048946745843803049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04AtanDown ^ 2) = (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) := pow_two q11EdgeS003G020082P04AtanDown
  have hBridge8 : (q11EdgeS003G020082P04AtanDown ^ 2) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P04AtanDown ^ 2)) = N3.frac (-929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082P04AtanH5_exact : hsum (-q11EdgeS003G020082P04AtanDown ^ 2) 5 1 = q11EdgeS003G020082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30480304243 : Int) * (-30480304243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (929048946745843803049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04AtanDown ^ 2) = (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) := pow_two q11EdgeS003G020082P04AtanDown
  have hBridge8 : (q11EdgeS003G020082P04AtanDown ^ 2) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P04AtanDown ^ 2)) = N3.frac (-929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-929048946745843803049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH6)) = q11EdgeS003G020082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P04AtanDown ^ 2) 5 0 q11EdgeS003G020082P04AtanH6 q11EdgeS003G020082P04AtanH5 q11EdgeS003G020082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ed74989ff1221d1d : q11EdgeS003G020082P04AtanH4 = N3.frac (3316184563419517636214543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P04AtanH4_exact : hsum (-q11EdgeS003G020082P04AtanDown ^ 2) 4 2 = q11EdgeS003G020082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30480304243 : Int) * (-30480304243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (929048946745843803049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04AtanDown ^ 2) = (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) := pow_two q11EdgeS003G020082P04AtanDown
  have hBridge8 : (q11EdgeS003G020082P04AtanDown ^ 2) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P04AtanDown ^ 2)) = N3.frac (-929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P04AtanH4 = N3.frac (3316184563419517636214543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ed74989ff1221d1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-929048946745843803049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-929048946745843803049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH5) = N3.frac (-929048946745843803049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-929048946745843803049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316184563419517636214543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH5)) = N3.frac (3316184563419517636214543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316184563419517636214543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316184563419517636214543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH5)) = q11EdgeS003G020082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P04AtanDown ^ 2) 4 1 q11EdgeS003G020082P04AtanH5 q11EdgeS003G020082P04AtanH4 q11EdgeS003G020082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4a8b38cd7662ea47 : q11EdgeS003G020082P04AtanH3 = N3.frac (9021475096553943705330272768871057766646671818415) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P04AtanH3_exact : hsum (-q11EdgeS003G020082P04AtanDown ^ 2) 3 3 = q11EdgeS003G020082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30480304243 : Int) * (-30480304243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (929048946745843803049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04AtanDown ^ 2) = (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) := pow_two q11EdgeS003G020082P04AtanDown
  have hBridge8 : (q11EdgeS003G020082P04AtanDown ^ 2) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P04AtanDown ^ 2)) = N3.frac (-929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P04AtanH3 = N3.frac (9021475096553943705330272768871057766646671818415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4a8b38cd7662ea47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P04AtanH4 = N3.frac (3316184563419517636214543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ed74989ff1221d1d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-929048946745843803049 : Int) * (3316184563419517636214543 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3080897775859728722146733365849059639201541607 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH4) = N3.frac (-3080897775859728722146733365849059639201541607) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3080897775859728722146733365849059639201541607 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9021475096553943705330272768871057766646671818415 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH4)) = N3.frac (9021475096553943705330272768871057766646671818415) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9021475096553943705330272768871057766646671818415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9021475096553943705330272768871057766646671818415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH4)) = q11EdgeS003G020082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P04AtanDown ^ 2) 3 2 q11EdgeS003G020082P04AtanH4 q11EdgeS003G020082P04AtanH3 q11EdgeS003G020082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ae4cb75bef9835e1 : q11EdgeS003G020082P04AtanH2 = N3.frac (19089733913620706314135612938505040838781816483284864124723040868614911837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P04AtanH2_exact : hsum (-q11EdgeS003G020082P04AtanDown ^ 2) 2 4 = q11EdgeS003G020082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30480304243 : Int) * (-30480304243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (929048946745843803049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04AtanDown ^ 2) = (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) := pow_two q11EdgeS003G020082P04AtanDown
  have hBridge8 : (q11EdgeS003G020082P04AtanDown ^ 2) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P04AtanDown ^ 2)) = N3.frac (-929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P04AtanH2 = N3.frac (19089733913620706314135612938505040838781816483284864124723040868614911837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ae4cb75bef9835e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P04AtanH3 = N3.frac (9021475096553943705330272768871057766646671818415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4a8b38cd7662ea47
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-929048946745843803049 : Int) * (9021475096553943705330272768871057766646671818415 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-8381391936547300926706062345374743082531517514289481237495255951347335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH3) = N3.frac (-8381391936547300926706062345374743082531517514289481237495255951347335) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-8381391936547300926706062345374743082531517514289481237495255951347335 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19089733913620706314135612938505040838781816483284864124723040868614911837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH3)) = N3.frac (19089733913620706314135612938505040838781816483284864124723040868614911837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19089733913620706314135612938505040838781816483284864124723040868614911837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19089733913620706314135612938505040838781816483284864124723040868614911837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH3)) = q11EdgeS003G020082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P04AtanDown ^ 2) 2 3 q11EdgeS003G020082P04AtanH3 q11EdgeS003G020082P04AtanH2 q11EdgeS003G020082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_127ae34b05b039f2 : q11EdgeS003G020082P04AtanH1 = N3.frac (9619237462535185803819412764221928450727030341870689172882435397381951137637042984557331051379867) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P04AtanH1_exact : hsum (-q11EdgeS003G020082P04AtanDown ^ 2) 1 5 = q11EdgeS003G020082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30480304243 : Int) * (-30480304243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (929048946745843803049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04AtanDown ^ 2) = (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) := pow_two q11EdgeS003G020082P04AtanDown
  have hBridge8 : (q11EdgeS003G020082P04AtanDown ^ 2) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P04AtanDown ^ 2)) = N3.frac (-929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P04AtanH1 = N3.frac (9619237462535185803819412764221928450727030341870689172882435397381951137637042984557331051379867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_127ae34b05b039f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P04AtanH2 = N3.frac (19089733913620706314135612938505040838781816483284864124723040868614911837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ae4cb75bef9835e1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-929048946745843803049 : Int) * (19089733913620706314135612938505040838781816483284864124723040868614911837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-17735297186107731986251574160230503828140452355615316527068731659704265787331371991579926791013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH2) = N3.frac (-17735297186107731986251574160230503828140452355615316527068731659704265787331371991579926791013) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-17735297186107731986251574160230503828140452355615316527068731659704265787331371991579926791013 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9619237462535185803819412764221928450727030341870689172882435397381951137637042984557331051379867 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH2)) = N3.frac (9619237462535185803819412764221928450727030341870689172882435397381951137637042984557331051379867) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9619237462535185803819412764221928450727030341870689172882435397381951137637042984557331051379867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9619237462535185803819412764221928450727030341870689172882435397381951137637042984557331051379867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH2)) = q11EdgeS003G020082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P04AtanDown ^ 2) 1 4 q11EdgeS003G020082P04AtanH2 q11EdgeS003G020082P04AtanH1 q11EdgeS003G020082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_858b55fa1579343a : q11EdgeS003G020082P04AtanH0 = N3.frac (8728852151679373232604558688768011961431566443468461448720690657503995243325219819457340897814400430054173183508007701677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P04AtanH0_exact : hsum (-q11EdgeS003G020082P04AtanDown ^ 2) 0 6 = q11EdgeS003G020082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30480304243 : Int) * (-30480304243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (929048946745843803049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P04AtanDown ^ 2) = (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) := pow_two q11EdgeS003G020082P04AtanDown
  have hBridge8 : (q11EdgeS003G020082P04AtanDown ^ 2) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P04AtanDown ^ 2)) = N3.frac (-929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P04AtanH0 = N3.frac (8728852151679373232604558688768011961431566443468461448720690657503995243325219819457340897814400430054173183508007701677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_858b55fa1579343a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P04AtanH1 = N3.frac (9619237462535185803819412764221928450727030341870689172882435397381951137637042984557331051379867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_127ae34b05b039f2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-929048946745843803049 : Int) * (9619237462535185803819412764221928450727030341870689172882435397381951137637042984557331051379867 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-8936742433066477510441243839835835982916537149956004363522887821536016722001605729886786868878462451104639622431814483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH1) = N3.frac (-8936742433066477510441243839835835982916537149956004363522887821536016722001605729886786868878462451104639622431814483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-8936742433066477510441243839835835982916537149956004363522887821536016722001605729886786868878462451104639622431814483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8728852151679373232604558688768011961431566443468461448720690657503995243325219819457340897814400430054173183508007701677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH1)) = N3.frac (8728852151679373232604558688768011961431566443468461448720690657503995243325219819457340897814400430054173183508007701677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8728852151679373232604558688768011961431566443468461448720690657503995243325219819457340897814400430054173183508007701677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8728852151679373232604558688768011961431566443468461448720690657503995243325219819457340897814400430054173183508007701677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P04AtanDown ^ 2)) * q11EdgeS003G020082P04AtanH1)) = q11EdgeS003G020082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P04AtanDown ^ 2) 0 5 q11EdgeS003G020082P04AtanH1 q11EdgeS003G020082P04AtanH0 q11EdgeS003G020082P04AtanH1_exact hBridge33
theorem q11EdgeS003G020082P04AtanP0_exact : (q11EdgeS003G020082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G020082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ec3edd1971e86a5a : q11EdgeS003G020082P04AtanP1 = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P04AtanP1_exact : (q11EdgeS003G020082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G020082P04AtanP1 = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ec3edd1971e86a5a
  have hBridge2 : q11EdgeS003G020082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30480304243 : Int) * (-30480304243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (929048946745843803049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P04AtanDown ^ 2) = (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) := pow_two q11EdgeS003G020082P04AtanDown
  have hBridge10 : (q11EdgeS003G020082P04AtanDown ^ 2) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (929048946745843803049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (929048946745843803049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P04AtanP0 * (q11EdgeS003G020082P04AtanDown ^ 2)) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (929048946745843803049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (929048946745843803049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P04AtanP0 * (q11EdgeS003G020082P04AtanDown ^ 2)) = q11EdgeS003G020082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P04AtanDown ^ 2) 0 q11EdgeS003G020082P04AtanP0 q11EdgeS003G020082P04AtanP1 q11EdgeS003G020082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8799858a4ae8c713 : q11EdgeS003G020082P04AtanP2 = N3.frac (863131945449561714762893051254595501696401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P04AtanP2_exact : (q11EdgeS003G020082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G020082P04AtanP2 = N3.frac (863131945449561714762893051254595501696401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8799858a4ae8c713
  have hBridge2 : q11EdgeS003G020082P04AtanP1 = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ec3edd1971e86a5a
  have hBridge3 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30480304243 : Int) * (-30480304243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (929048946745843803049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P04AtanDown ^ 2) = (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) := pow_two q11EdgeS003G020082P04AtanDown
  have hBridge10 : (q11EdgeS003G020082P04AtanDown ^ 2) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (929048946745843803049 : Int) * (929048946745843803049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (863131945449561714762893051254595501696401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P04AtanP1 * (q11EdgeS003G020082P04AtanDown ^ 2)) = N3.frac (863131945449561714762893051254595501696401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (863131945449561714762893051254595501696401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (863131945449561714762893051254595501696401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P04AtanP1 * (q11EdgeS003G020082P04AtanDown ^ 2)) = q11EdgeS003G020082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P04AtanDown ^ 2) 1 q11EdgeS003G020082P04AtanP1 q11EdgeS003G020082P04AtanP2 q11EdgeS003G020082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_16340b969a5a24f9 : q11EdgeS003G020082P04AtanP3 = N3.frac (801891824822606419989601548527791849160765750766757852836126649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P04AtanP3_exact : (q11EdgeS003G020082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G020082P04AtanP3 = N3.frac (801891824822606419989601548527791849160765750766757852836126649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_16340b969a5a24f9
  have hBridge2 : q11EdgeS003G020082P04AtanP2 = N3.frac (863131945449561714762893051254595501696401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8799858a4ae8c713
  have hBridge3 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30480304243 : Int) * (-30480304243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (929048946745843803049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P04AtanDown ^ 2) = (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) := pow_two q11EdgeS003G020082P04AtanDown
  have hBridge10 : (q11EdgeS003G020082P04AtanDown ^ 2) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (863131945449561714762893051254595501696401 : Int) * (929048946745843803049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (801891824822606419989601548527791849160765750766757852836126649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P04AtanP2 * (q11EdgeS003G020082P04AtanDown ^ 2)) = N3.frac (801891824822606419989601548527791849160765750766757852836126649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (801891824822606419989601548527791849160765750766757852836126649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (801891824822606419989601548527791849160765750766757852836126649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P04AtanP2 * (q11EdgeS003G020082P04AtanDown ^ 2)) = q11EdgeS003G020082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P04AtanDown ^ 2) 2 q11EdgeS003G020082P04AtanP2 q11EdgeS003G020082P04AtanP3 q11EdgeS003G020082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f95e699287eba324 : q11EdgeS003G020082P04AtanP4 = N3.frac (744996755255545179723767921693280223158348205151084761567532938702944124468776352801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P04AtanP4_exact : (q11EdgeS003G020082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G020082P04AtanP4 = N3.frac (744996755255545179723767921693280223158348205151084761567532938702944124468776352801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f95e699287eba324
  have hBridge2 : q11EdgeS003G020082P04AtanP3 = N3.frac (801891824822606419989601548527791849160765750766757852836126649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_16340b969a5a24f9
  have hBridge3 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30480304243 : Int) * (-30480304243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (929048946745843803049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P04AtanDown ^ 2) = (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) := pow_two q11EdgeS003G020082P04AtanDown
  have hBridge10 : (q11EdgeS003G020082P04AtanDown ^ 2) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (801891824822606419989601548527791849160765750766757852836126649 : Int) * (929048946745843803049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (744996755255545179723767921693280223158348205151084761567532938702944124468776352801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P04AtanP3 * (q11EdgeS003G020082P04AtanDown ^ 2)) = N3.frac (744996755255545179723767921693280223158348205151084761567532938702944124468776352801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (744996755255545179723767921693280223158348205151084761567532938702944124468776352801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (744996755255545179723767921693280223158348205151084761567532938702944124468776352801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P04AtanP3 * (q11EdgeS003G020082P04AtanDown ^ 2)) = q11EdgeS003G020082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P04AtanDown ^ 2) 3 q11EdgeS003G020082P04AtanP3 q11EdgeS003G020082P04AtanP4 q11EdgeS003G020082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4ac3e7fddc597236 : q11EdgeS003G020082P04AtanP5 = N3.frac (692138450799235423076708053488767796619495140444688895953846094717533007581388327566234969574537583490249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P04AtanP5_exact : (q11EdgeS003G020082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G020082P04AtanP5 = N3.frac (692138450799235423076708053488767796619495140444688895953846094717533007581388327566234969574537583490249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4ac3e7fddc597236
  have hBridge2 : q11EdgeS003G020082P04AtanP4 = N3.frac (744996755255545179723767921693280223158348205151084761567532938702944124468776352801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f95e699287eba324
  have hBridge3 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30480304243 : Int) * (-30480304243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (929048946745843803049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P04AtanDown ^ 2) = (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) := pow_two q11EdgeS003G020082P04AtanDown
  have hBridge10 : (q11EdgeS003G020082P04AtanDown ^ 2) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (744996755255545179723767921693280223158348205151084761567532938702944124468776352801 : Int) * (929048946745843803049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (692138450799235423076708053488767796619495140444688895953846094717533007581388327566234969574537583490249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P04AtanP4 * (q11EdgeS003G020082P04AtanDown ^ 2)) = N3.frac (692138450799235423076708053488767796619495140444688895953846094717533007581388327566234969574537583490249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (692138450799235423076708053488767796619495140444688895953846094717533007581388327566234969574537583490249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (692138450799235423076708053488767796619495140444688895953846094717533007581388327566234969574537583490249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P04AtanP4 * (q11EdgeS003G020082P04AtanDown ^ 2)) = q11EdgeS003G020082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P04AtanDown ^ 2) 4 q11EdgeS003G020082P04AtanP4 q11EdgeS003G020082P04AtanP5 q11EdgeS003G020082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aa555575c82aa7a0 : q11EdgeS003G020082P04AtanP6 = N3.frac (643030498717329701795824615772459775353633009117824611607465518135417848076260322735802963294864662528810751473503669167969201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P04AtanP6_exact : (q11EdgeS003G020082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G020082P04AtanP6 = N3.frac (643030498717329701795824615772459775353633009117824611607465518135417848076260322735802963294864662528810751473503669167969201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aa555575c82aa7a0
  have hBridge2 : q11EdgeS003G020082P04AtanP5 = N3.frac (692138450799235423076708053488767796619495140444688895953846094717533007581388327566234969574537583490249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4ac3e7fddc597236
  have hBridge3 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30480304243 : Int) * (-30480304243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (929048946745843803049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P04AtanDown ^ 2) = (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanDown) := pow_two q11EdgeS003G020082P04AtanDown
  have hBridge10 : (q11EdgeS003G020082P04AtanDown ^ 2) = N3.frac (929048946745843803049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (692138450799235423076708053488767796619495140444688895953846094717533007581388327566234969574537583490249 : Int) * (929048946745843803049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (643030498717329701795824615772459775353633009117824611607465518135417848076260322735802963294864662528810751473503669167969201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P04AtanP5 * (q11EdgeS003G020082P04AtanDown ^ 2)) = N3.frac (643030498717329701795824615772459775353633009117824611607465518135417848076260322735802963294864662528810751473503669167969201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (643030498717329701795824615772459775353633009117824611607465518135417848076260322735802963294864662528810751473503669167969201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (643030498717329701795824615772459775353633009117824611607465518135417848076260322735802963294864662528810751473503669167969201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P04AtanP5 * (q11EdgeS003G020082P04AtanDown ^ 2)) = q11EdgeS003G020082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P04AtanDown ^ 2) 5 q11EdgeS003G020082P04AtanP5 q11EdgeS003G020082P04AtanP6 q11EdgeS003G020082P04AtanP5_exact hBridge19
def q11EdgeS003G020082P04AtanSeries : QI := ⟨((-1045344525757321742072806974645193798600965022038552125375777761856446939725689880775292764082821007210835585233206680503369439210510221966672245231485717787 : Rat) / (45045 * 2 ^ 507)), ((-1045344525740156181020727833483836938168808649419136850933161712262756384894631463929657326294439361496030041396156630937294846630249060030834540606644024037 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G020082P04AtanShifted : QI := ⟨((341251469197337935080974719307875299236492469111756305720947263035115008445444747400552072281872793177684804596214668013337778205401662434324997711917001141102236482595797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((341251469198974970554781702342402446370229162481829306687819030239445174052160977881000162509409765074612930985919187273014061602695878918955764924121524425795221920224299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G020082P04AtanPositive : QI := ⟨((2486064568210753658592309194613822951204164491562595321960591898309458287152026235572198805715674140136163048750146864290734621925103449133669207241236745122970027070516181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2486064568212390694075115804109085066021906563954494446206980184127314444790131312468411687621619837944023603198251063284228147185588946343312803513567575019606810330731563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G020082P04AtanValue : QI := ⟨((759325098679 : Rat) / 549755813888), ((94915637335 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_604f2bae2b37daa0 : q11EdgeS003G020082P04AtanSeries.lo = N3.frac (-1045344525757321742072806974645193798600965022038552125375777761856446939725689880775292764082821007210835585233206680503369439210510221966672245231485717787) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36bd75afd5c2285c : q11EdgeS003G020082P04AtanSeries.hi = N3.frac (-1045344525740156181020727833483836938168808649419136850933161712262756384894631463929657326294439361496030041396156630937294846630249060030834540606644024037) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P04AtanSeries_exact : atser q11EdgeS003G020082P04AtanRatio = q11EdgeS003G020082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082P04AtanRatio q11EdgeS003G020082P04AtanDown q11EdgeS003G020082P04AtanUp q11EdgeS003G020082P04AtanH0 q11EdgeS003G020082P04AtanP6 q11EdgeS003G020082P04AtanSeries
    q11EdgeS003G020082P04AtanDown_exact q11EdgeS003G020082P04AtanUp_exact q11EdgeS003G020082P04AtanH0_exact q11EdgeS003G020082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P04AtanDown = N3.frac (-30480304243) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G020082P04AtanUp = N3.frac (-60960608485) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G020082P04AtanH0 = N3.frac (8728852151679373232604558688768011961431566443468461448720690657503995243325219819457340897814400430054173183508007701677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_858b55fa1579343a
  have hBridge7 : q11EdgeS003G020082P04AtanP6 = N3.frac (643030498717329701795824615772459775353633009117824611607465518135417848076260322735802963294864662528810751473503669167969201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aa555575c82aa7a0
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-30480304243 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30480304242 rfl
  have hBridge11 : q11EdgeS003G020082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-30480304243 : Int) * (8728852151679373232604558688768011961431566443468461448720690657503995243325219819457340897814400430054173183508007701677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-266058069275352479517337356142398151430697327020988165132123194369809486004577515091913281725149698854681239605135944773902141315511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanH0) = N3.frac (-266058069275352479517337356142398151430697327020988165132123194369809486004577515091913281725149698854681239605135944773902141315511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G020082P04AtanDown) = N3.frac (30480304243) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-30480304243) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (30480304243 : Int) * (643030498717329701795824615772459775353633009117824611607465518135417848076260322735802963294864662528810751473503669167969201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (19599765238432230567277197755813150413258167033278887196108858282899170083296766902656644430128436633387673457881852389416519916933619843 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G020082P04AtanDown) * q11EdgeS003G020082P04AtanP6) = N3.frac (19599765238432230567277197755813150413258167033278887196108858282899170083296766902656644430128436633387673457881852389416519916933619843) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19599765238432230567277197755813150413258167033278887196108858282899170083296766902656644430128436633387673457881852389416519916933619843 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (19599765238432230567277197755813150413258167033278887196108858282899170083296766902656644430128436633387673457881852389416519916933619843 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G020082P04AtanDown) * q11EdgeS003G020082P04AtanP6) / (13 : Rat)) = N3.frac (19599765238432230567277197755813150413258167033278887196108858282899170083296766902656644430128436633387673457881852389416519916933619843) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-266058069275352479517337356142398151430697327020988165132123194369809486004577515091913281725149698854681239605135944773902141315511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (19599765238432230567277197755813150413258167033278887196108858282899170083296766902656644430128436633387673457881852389416519916933619843 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1045344525757321742072806974645193798600965022038552125375777761856446939725689880775292764082821007210835585233206680503369439210510221966672245231485717787 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanH0) - (((-q11EdgeS003G020082P04AtanDown) * q11EdgeS003G020082P04AtanP6) / (13 : Rat))) = N3.frac (-1045344525757321742072806974645193798600965022038552125375777761856446939725689880775292764082821007210835585233206680503369439210510221966672245231485717787) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-266058069275352479517337356142398151430697327020988165132123194369809486004577515091913281725149698854681239605135944773902141315511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (19599765238432230567277197755813150413258167033278887196108858282899170083296766902656644430128436633387673457881852389416519916933619843 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1045344525757321606246433872309835967369984574253419761496680221233758670691301980284044086836226371800289684443140811126792376089273163310189220881500205797 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanH0) + (((-q11EdgeS003G020082P04AtanDown) * q11EdgeS003G020082P04AtanP6) / (13 : Rat))) = N3.frac (-1045344525757321606246433872309835967369984574253419761496680221233758670691301980284044086836226371800289684443140811126792376089273163310189220881500205797) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-60960608485 : Int) * 549755813888 - (-30480304243 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G020082P04AtanUp - q11EdgeS003G020082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1045344525757321606246433872309835967369984574253419761496680221233758670691301980284044086836226371800289684443140811126792376089273163310189220881500205797 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1045344525740156181020727833483836938168808649419136850933161712262756384894631463929657326294439361496030041396156630937294846630249060030834540606644024037 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanH0) + (((-q11EdgeS003G020082P04AtanDown) * q11EdgeS003G020082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P04AtanUp - q11EdgeS003G020082P04AtanDown)) = N3.frac (-1045344525740156181020727833483836938168808649419136850933161712262756384894631463929657326294439361496030041396156630937294846630249060030834540606644024037) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G020082P04AtanSeries.lo = N3.frac (-1045344525757321742072806974645193798600965022038552125375777761856446939725689880775292764082821007210835585233206680503369439210510221966672245231485717787) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_604f2bae2b37daa0
  have hBridge53 : q11EdgeS003G020082P04AtanSeries.hi = N3.frac (-1045344525740156181020727833483836938168808649419136850933161712262756384894631463929657326294439361496030041396156630937294846630249060030834540606644024037) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36bd75afd5c2285c
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1045344525757321742072806974645193798600965022038552125375777761856446939725689880775292764082821007210835585233206680503369439210510221966672245231485717787 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1045344525757321742072806974645193798600965022038552125375777761856446939725689880775292764082821007210835585233206680503369439210510221966672245231485717787 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanH0) - (((-q11EdgeS003G020082P04AtanDown) * q11EdgeS003G020082P04AtanP6) / (13 : Rat))) = q11EdgeS003G020082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1045344525740156181020727833483836938168808649419136850933161712262756384894631463929657326294439361496030041396156630937294846630249060030834540606644024037 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1045344525740156181020727833483836938168808649419136850933161712262756384894631463929657326294439361496030041396156630937294846630249060030834540606644024037 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G020082P04AtanDown * q11EdgeS003G020082P04AtanH0) + (((-q11EdgeS003G020082P04AtanDown) * q11EdgeS003G020082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P04AtanUp - q11EdgeS003G020082P04AtanDown)) = q11EdgeS003G020082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_58794ee8a818547c : q11EdgeS003G020082P04AtanShifted.lo = N3.frac (341251469197337935080974719307875299236492469111756305720947263035115008445444747400552072281872793177684804596214668013337778205401662434324997711917001141102236482595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ececed6b6169d57 : q11EdgeS003G020082P04AtanShifted.hi = N3.frac (341251469198974970554781702342402446370229162481829306687819030239445174052160977881000162509409765074612930985919187273014061602695878918955764924121524425795221920224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P04AtanShifted_exact : atanS q11EdgeS003G020082P04AtanReduced = q11EdgeS003G020082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082P04AtanReduced q11EdgeS003G020082P04AtanRatio q11EdgeS003G020082P04AtanIndex q11EdgeS003G020082P04AtanSeries q11EdgeS003G020082P04AtanShifted
    q11EdgeS003G020082P04AtanIndex_exact q11EdgeS003G020082P04AtanRatio_exact q11EdgeS003G020082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G020082P04AtanSeries.lo = N3.frac (-1045344525757321742072806974645193798600965022038552125375777761856446939725689880775292764082821007210835585233206680503369439210510221966672245231485717787) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_604f2bae2b37daa0
  have hBridge9 : q11EdgeS003G020082P04AtanSeries.hi = N3.frac (-1045344525740156181020727833483836938168808649419136850933161712262756384894631463929657326294439361496030041396156630937294846630249060030834540606644024037) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36bd75afd5c2285c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1045344525757321742072806974645193798600965022038552125375777761856446939725689880775292764082821007210835585233206680503369439210510221966672245231485717787 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (341251469197337935080974719307875299236492469111756305720947263035115008445444747400552072281872793177684804596214668013337778205401662434324997711917001141102236482595797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G020082P04AtanSeries.lo) = N3.frac (341251469197337935080974719307875299236492469111756305720947263035115008445444747400552072281872793177684804596214668013337778205401662434324997711917001141102236482595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1045344525740156181020727833483836938168808649419136850933161712262756384894631463929657326294439361496030041396156630937294846630249060030834540606644024037 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (341251469198974970554781702342402446370229162481829306687819030239445174052160977881000162509409765074612930985919187273014061602695878918955764924121524425795221920224299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G020082P04AtanSeries.hi) = N3.frac (341251469198974970554781702342402446370229162481829306687819030239445174052160977881000162509409765074612930985919187273014061602695878918955764924121524425795221920224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G020082P04AtanShifted.lo = N3.frac (341251469197337935080974719307875299236492469111756305720947263035115008445444747400552072281872793177684804596214668013337778205401662434324997711917001141102236482595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58794ee8a818547c
  have hBridge21 : q11EdgeS003G020082P04AtanShifted.hi = N3.frac (341251469198974970554781702342402446370229162481829306687819030239445174052160977881000162509409765074612930985919187273014061602695878918955764924121524425795221920224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ececed6b6169d57
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (341251469197337935080974719307875299236492469111756305720947263035115008445444747400552072281872793177684804596214668013337778205401662434324997711917001141102236482595797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (341251469197337935080974719307875299236492469111756305720947263035115008445444747400552072281872793177684804596214668013337778205401662434324997711917001141102236482595797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G020082P04AtanSeries.lo) = q11EdgeS003G020082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (341251469198974970554781702342402446370229162481829306687819030239445174052160977881000162509409765074612930985919187273014061602695878918955764924121524425795221920224299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (341251469198974970554781702342402446370229162481829306687819030239445174052160977881000162509409765074612930985919187273014061602695878918955764924121524425795221920224299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G020082P04AtanSeries.hi) = q11EdgeS003G020082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G020082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5215b9d3d404a1c3 : q11EdgeS003G020082P04AtanPositive.lo = N3.frac (2486064568210753658592309194613822951204164491562595321960591898309458287152026235572198805715674140136163048750146864290734621925103449133669207241236745122970027070516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05d9bc9ad004082d : q11EdgeS003G020082P04AtanPositive.hi = N3.frac (2486064568212390694075115804109085066021906563954494446206980184127314444790131312468411687621619837944023603198251063284228147185588946343312803513567575019606810330731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P04AtanPositive_exact : atanP q11EdgeS003G020082P04AtanMagnitude = q11EdgeS003G020082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082P04AtanMagnitude q11EdgeS003G020082P04AtanReduced q11EdgeS003G020082P04AtanShifted q11EdgeS003G020082P04AtanPositive
    q11EdgeS003G020082P04AtanReduced_exact q11EdgeS003G020082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P04AtanMagnitude = N3.frac (2049263204888678943019) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (1 : Int) * 393247049725000000000 < (2049263204888678943019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1656016155163678943018 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082P04AtanShifted.lo = N3.frac (341251469197337935080974719307875299236492469111756305720947263035115008445444747400552072281872793177684804596214668013337778205401662434324997711917001141102236482595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58794ee8a818547c
  have hBridge24 : q11EdgeS003G020082P04AtanShifted.hi = N3.frac (341251469198974970554781702342402446370229162481829306687819030239445174052160977881000162509409765074612930985919187273014061602695878918955764924121524425795221920224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ececed6b6169d57
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (341251469198974970554781702342402446370229162481829306687819030239445174052160977881000162509409765074612930985919187273014061602695878918955764924121524425795221920224299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2486064568210753658592309194613822951204164491562595321960591898309458287152026235572198805715674140136163048750146864290734621925103449133669207241236745122970027070516181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P04AtanShifted.hi) = N3.frac (2486064568210753658592309194613822951204164491562595321960591898309458287152026235572198805715674140136163048750146864290734621925103449133669207241236745122970027070516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (341251469197337935080974719307875299236492469111756305720947263035115008445444747400552072281872793177684804596214668013337778205401662434324997711917001141102236482595797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2486064568212390694075115804109085066021906563954494446206980184127314444790131312468411687621619837944023603198251063284228147185588946343312803513567575019606810330731563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P04AtanShifted.lo) = N3.frac (2486064568212390694075115804109085066021906563954494446206980184127314444790131312468411687621619837944023603198251063284228147185588946343312803513567575019606810330731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082P04AtanPositive.lo = N3.frac (2486064568210753658592309194613822951204164491562595321960591898309458287152026235572198805715674140136163048750146864290734621925103449133669207241236745122970027070516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5215b9d3d404a1c3
  have hBridge46 : q11EdgeS003G020082P04AtanPositive.hi = N3.frac (2486064568212390694075115804109085066021906563954494446206980184127314444790131312468411687621619837944023603198251063284228147185588946343312803513567575019606810330731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05d9bc9ad004082d
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2486064568210753658592309194613822951204164491562595321960591898309458287152026235572198805715674140136163048750146864290734621925103449133669207241236745122970027070516181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2486064568210753658592309194613822951204164491562595321960591898309458287152026235572198805715674140136163048750146864290734621925103449133669207241236745122970027070516181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P04AtanShifted.hi) = q11EdgeS003G020082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2486064568212390694075115804109085066021906563954494446206980184127314444790131312468411687621619837944023603198251063284228147185588946343312803513567575019606810330731563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2486064568212390694075115804109085066021906563954494446206980184127314444790131312468411687621619837944023603198251063284228147185588946343312803513567575019606810330731563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P04AtanShifted.lo) = q11EdgeS003G020082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082P04AtanValue_exact : atanI q11EdgeS003G020082P04AtanArgument = q11EdgeS003G020082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082P04AtanArgument q11EdgeS003G020082P04AtanMagnitude q11EdgeS003G020082P04AtanPositive q11EdgeS003G020082P04AtanValue
    q11EdgeS003G020082P04AtanMagnitude_exact q11EdgeS003G020082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P04AtanArgument = N3.frac (2049263204888678943019) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (0 : Int) * 393247049725000000000 ≤ (2049263204888678943019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2049263204888678943019 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P04AtanPositive.lo = N3.frac (2486064568210753658592309194613822951204164491562595321960591898309458287152026235572198805715674140136163048750146864290734621925103449133669207241236745122970027070516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5215b9d3d404a1c3
  have hBridge10 : q11EdgeS003G020082P04AtanPositive.hi = N3.frac (2486064568212390694075115804109085066021906563954494446206980184127314444790131312468411687621619837944023603198251063284228147185588946343312803513567575019606810330731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05d9bc9ad004082d
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1518650197358 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2486064568210753658592309194613822951204164491562595321960591898309458287152026235572198805715674140136163048750146864290734621925103449133669207241236745122970027070516181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 956796777273045038569023189199281177582934897771809806439982898663659045273903505761970977192315566485199326264956019163795186938870406216503521248195751962030907857043456 rfl
  have hInt13 : (2486064568210753658592309194613822951204164491562595321960591898309458287152026235572198805715674140136163048750146864290734621925103449133669207241236745122970027070516181 : Int) * 1099511627776 < ((1518650197358 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 843128514873948498232052615165943478320368824933388599837786384489299290407841676424514634487620380278249046373300125838770625086390916172256043269180248037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G020082P04AtanPositive.lo) = N3.frac (1518650197358) 1099511627776 := root129_rdn_cert (1518650197358 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1518650197360 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2486064568212390694075115804109085066021906563954494446206980184127314444790131312468411687621619837944023603198251063284228147185588946343312803513567575019606810330731563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 956811033553816768915173007873852102216267071201864828691572946808469331876833917801896894897332728978676106223386666234212823929545546032780525970895142237953751030693887 rfl
  have hInt17 : (2486064568212390694075115804109085066021906563954494446206980184127314444790131312468411687621619837944023603198251063284228147185588946343312803513567575019606810330731563 : Int) * 1099511627776 ≤ (1518650197360 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 843114258593176767885902796491372553687036651503333577586196336344489003804911264384588716782603217784772266414869478768352988095715776355979038546480857762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G020082P04AtanPositive.hi) = N3.frac (1518650197360) 1099511627776 := root129_rup_cert (1518650197360 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082P04AtanValue.lo = N3.frac (759325098679) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G020082P04AtanValue.hi = N3.frac (94915637335) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1518650197358 : Int) * 549755813888 = (759325098679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082P04AtanPositive.lo) = q11EdgeS003G020082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1518650197360 : Int) * 68719476736 = (94915637335 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082P04AtanPositive.hi) = q11EdgeS003G020082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082P04 : EV := ⟨⟨((-426775471985 : Rat) / 1099511627776), ((-426775469533 : Rat) / 1099511627776)⟩, ⟨((1085703901585 : Rat) / 2199023255552), ((1085703904631 : Rat) / 2199023255552)⟩, ⟨((759325098679 : Rat) / 549755813888), ((94915637335 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G020082P04AtU_exact : edge q11EdgeS003G020082P04U q11EdgeS003G020082Y = q11EdgeS003G020082P04 := by
  refine q11Edge082_exact q11EdgeS003G020082P04U q11EdgeS003G020082Y q11EdgeS003G020082P04LogArgument q11EdgeS003G020082P04AtanArgument q11EdgeS003G020082P04LogValue q11EdgeS003G020082P04AtanValue q11EdgeS003G020082P04
    q11EdgeS003G020082P04LogArgument_exact q11EdgeS003G020082P04AtanArgument_exact q11EdgeS003G020082P04LogValue_exact q11EdgeS003G020082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P04U = N3.frac (2049263204888678943019) (1273591196524462405000) := rfl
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
  have hInt17 : 0 < (1273591196524462405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273591196524462404999 rfl
  have hInt18 : (0 : Int) * 1273591196524462405000 ≤ (2049263204888678943019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2049263204888678943019 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082P04LogValue.lo = N3.frac (1085703901585) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G020082P04LogValue.hi = N3.frac (1085703904631) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1085703901585 : Int) * (2199023255552 : Int) = (1085703901585 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P04LogValue.lo) = N3.frac (1085703901585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1085703904631 : Int) * (2199023255552 : Int) = (1085703904631 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P04LogValue.hi) = N3.frac (1085703904631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082P04AtanValue.lo = N3.frac (759325098679) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G020082P04AtanValue.hi = N3.frac (94915637335) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1085703901585 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1113319353967 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1113319353967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2049263204888678943019 : Int) * (-1113319353967 : Int) * (2800656659223590345449731522560000 : Int) = (-2281484387375007996993989484606373 : Int) * 1273591196524462405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2281484387375007996993989484606373) (2800656659223590345449731522560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2188013015018429957382602752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (759325098679 : Int) * (2188013015018429957382602752 : Int) = (933132358867691390041484375 : Int) * 254718239304892481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082P04AtanValue.lo) = N3.frac (933132358867691390041484375) (2188013015018429957382602752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2188013015018429957382602752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2281484387375007996993989484606373 : Int) * 2188013015018429957382602752 + (933132358867691390041484375 : Int) * 2800656659223590345449731522560000) * (2800656659223590345449731522560000 : Int) = (-1087074968024363017740889484606373 : Int) * 2800656659223590345449731522560000 * 2188013015018429957382602752 := rfl
  have hBridge57 : ((q11EdgeS003G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P04AtanValue.lo)) = N3.frac (-1087074968024363017740889484606373) (2800656659223590345449731522560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1085703904631 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1113319350921 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1113319350921) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2049263204888678943019 : Int) * (-1113319350921 : Int) * (2800656659223590345449731522560000 : Int) = (-2281484381132952274903073424170499 : Int) * 1273591196524462405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2281484381132952274903073424170499) (2800656659223590345449731522560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (273501626877303744672825344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (94915637335 : Int) * (273501626877303744672825344 : Int) = (116641544858615035883984375 : Int) * 254718239304892481 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082P04AtanValue.hi) = N3.frac (116641544858615035883984375) (273501626877303744672825344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (273501626877303744672825344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2281484381132952274903073424170499 : Int) * 273501626877303744672825344 + (116641544858615035883984375 : Int) * 2800656659223590345449731522560000) * (2800656659223590345449731522560000 : Int) = (-1087074961780734307451073424170499 : Int) * 2800656659223590345449731522560000 * 273501626877303744672825344 := rfl
  have hBridge77 : ((q11EdgeS003G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P04AtanValue.hi)) = N3.frac (-1087074961780734307451073424170499) (2800656659223590345449731522560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2800656659223590345449731522560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-426775471985 : Int) * 2800656659223590345449731522560000 ≤ (-1087074968024363017740889484606373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1070540863777404218401803628183552 rfl
  have hInt80 : (-1087074968024363017740889484606373 : Int) * 1099511627776 < ((-426775471985 : Int)+1) * 2800656659223590345449731522560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1730115795446186127047927894376447 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P04AtanValue.lo))) = N3.frac (-426775471985) 1099511627776 := root129_rdn_cert (-426775471985 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2800656659223590345449731522560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-426775469533 : Int)-1) * 2800656659223590345449731522560000 < (-1087074961780734307451073424170499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603435586480644846585255638859775 rfl
  have hInt84 : (-1087074961780734307451073424170499 : Int) * 1099511627776 ≤ (-426775469533 : Int) * 2800656659223590345449731522560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1197221072742945498864475883700224 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P04AtanValue.hi))) = N3.frac (-426775469533) 1099511627776 := root129_rup_cert (-426775469533 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082P04.g.lo = N3.frac (-426775471985) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-426775471985 : Int) * 1099511627776 = (-426775471985 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P04AtanValue.lo))) = q11EdgeS003G020082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082P04.g.hi = N3.frac (-426775469533) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-426775469533 : Int) * 1099511627776 = (-426775469533 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P04AtanValue.hi))) = q11EdgeS003G020082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082P04.l.lo = N3.frac (1085703901585) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085703901585 : Int) * 2199023255552 = (1085703901585 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P04LogValue.lo) = q11EdgeS003G020082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082P04.l.hi = N3.frac (1085703904631) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1085703904631 : Int) * 2199023255552 = (1085703904631 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P04LogValue.hi) = q11EdgeS003G020082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082P04.a.lo = N3.frac (759325098679) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (759325098679 : Int) * 549755813888 = (759325098679 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G020082P04AtanValue.lo = q11EdgeS003G020082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082P04.a.hi = N3.frac (94915637335) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (94915637335 : Int) * 68719476736 = (94915637335 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G020082P04AtanValue.hi = q11EdgeS003G020082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082P04_exact : edge (q11EdgeS003G020082X - pinnedEdge 4) q11EdgeS003G020082Y = q11EdgeS003G020082P04 := by
  rw [q11EdgeS003G020082P04U_exact]
  exact q11EdgeS003G020082P04AtU_exact

end Li2Lean.P0.Q11Data
end
