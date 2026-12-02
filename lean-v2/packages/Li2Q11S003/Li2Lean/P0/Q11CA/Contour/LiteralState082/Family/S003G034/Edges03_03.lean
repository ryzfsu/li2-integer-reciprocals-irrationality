/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G034.Coordinates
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
def q11EdgeS003G034082P03U : Rat := ((545498952452453005551 : Rat) / 326933110871448651250)
def q11EdgeS003G034082P03LogArgument : Rat := ((321221818602024794925644149836133236813601 : Rat) / 106885258984082936276358526765444126562500)
def q11EdgeS003G034082P03AtanArgument : Rat := ((545498952452453005551 : Rat) / 153794380506250000000)
theorem q11EdgeS003G034082P03U_exact : q11EdgeS003G034082X - pinnedEdge 3 = q11EdgeS003G034082P03U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (326933110871448651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 32 - (20 : Int) * 1307732443485794605000) * (326933110871448651250 : Int) = (545498952452453005551 : Int) * 1307732443485794605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G034082X - pinnedEdge 3) = N3.frac (545498952452453005551) (326933110871448651250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082P03U = N3.frac (545498952452453005551) (326933110871448651250) := rfl
  have hInt9 : (326933110871448651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (326933110871448651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (545498952452453005551 : Int) * 326933110871448651250 = (545498952452453005551 : Int) * 326933110871448651250 := rfl
  have hBridge12 : (q11EdgeS003G034082X - pinnedEdge 3) = q11EdgeS003G034082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082P03LogArgument_exact : q11EdgeS003G034082P03U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082P03LogArgument := by
  have hBridge1 : q11EdgeS003G034082P03U = N3.frac (545498952452453005551) (326933110871448651250) := rfl
  have hInt2 : (326933110871448651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (326933110871448651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (106885258984082936276358526765444126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545498952452453005551 : Int) * (545498952452453005551 : Int) * (106885258984082936276358526765444126562500 : Int) = (297569107126723584919355087336133236813601 : Int) * 326933110871448651250 * 326933110871448651250 := rfl
  have hBridge6 : (q11EdgeS003G034082P03U * q11EdgeS003G034082P03U) = N3.frac (297569107126723584919355087336133236813601) (106885258984082936276358526765444126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03U ^ 2) = (q11EdgeS003G034082P03U * q11EdgeS003G034082P03U) := pow_two q11EdgeS003G034082P03U
  have hBridge8 : (q11EdgeS003G034082P03U ^ 2) = N3.frac (297569107126723584919355087336133236813601) (106885258984082936276358526765444126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt10 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123035504405000000 : Int) * (123035504405000000 : Int) * (68406565749813079216869457129884241 : Int) = (15137735344192774404025000000000000 : Int) * 261546488697158921 * 261546488697158921 := rfl
  have hBridge14 : (q11EdgeS003G034082Y * q11EdgeS003G034082Y) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G034082Y ^ 2) = (q11EdgeS003G034082Y * q11EdgeS003G034082Y) := pow_two q11EdgeS003G034082Y
  have hBridge16 : (q11EdgeS003G034082Y ^ 2) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := hBridge15.trans hBridge14
  have hInt17 : (106885258984082936276358526765444126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (106885258984082936276358526765444126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((297569107126723584919355087336133236813601 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 106885258984082936276358526765444126562500) * (106885258984082936276358526765444126562500 : Int) = (321221818602024794925644149836133236813601 : Int) * 106885258984082936276358526765444126562500 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082P03U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (321221818602024794925644149836133236813601) (106885258984082936276358526765444126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082P03LogArgument = N3.frac (321221818602024794925644149836133236813601) (106885258984082936276358526765444126562500) := rfl
  have hInt23 : (106885258984082936276358526765444126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (106885258984082936276358526765444126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (321221818602024794925644149836133236813601 : Int) * 106885258984082936276358526765444126562500 = (321221818602024794925644149836133236813601 : Int) * 106885258984082936276358526765444126562500 := rfl
  have hBridge26 : ((q11EdgeS003G034082P03U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082P03AtanArgument_exact : q11EdgeS003G034082P03U / q11EdgeS003G034082Y = q11EdgeS003G034082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G034082P03U = N3.frac (545498952452453005551) (326933110871448651250) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (326933110871448651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153794380506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (545498952452453005551 : Int) * 261546488697158921 * (153794380506250000000 : Int) = (545498952452453005551 : Int) * 326933110871448651250 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082P03U / q11EdgeS003G034082Y) = N3.frac (545498952452453005551) (153794380506250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082P03AtanArgument = N3.frac (545498952452453005551) (153794380506250000000) := rfl
  have hInt10 : (153794380506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (153794380506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (545498952452453005551 : Int) * 153794380506250000000 = (545498952452453005551 : Int) * 153794380506250000000 := rfl
  have hBridge13 : (q11EdgeS003G034082P03U / q11EdgeS003G034082Y) = q11EdgeS003G034082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082P03LogK : Int := 2
def q11EdgeS003G034082P03LogDown : Rat := ((103261176987 : Rat) / 137438953472)
def q11EdgeS003G034082P03LogUp : Rat := ((826089415897 : Rat) / 1099511627776)
def q11EdgeS003G034082P03LogY : Rat := ((-34177776485 : Rat) / 240700130459)
theorem q11EdgeS003G034082P03LogK_exact : logRed q11EdgeS003G034082P03LogArgument = q11EdgeS003G034082P03LogK := by
  have hBridge1 : q11EdgeS003G034082P03LogArgument = N3.frac (321221818602024794925644149836133236813601) (106885258984082936276358526765444126562500) := rfl
  have hInt2 : (106885258984082936276358526765444126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-30393887591294125982246829239015083791099 : Int) * 321221818602024794925644149836133236813601 + (91342622352769154122121119615817966812807 : Int) * 106885258984082936276358526765444126562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082P03LogArgument.num = (321221818602024794925644149836133236813601 : Int) ∧ q11EdgeS003G034082P03LogArgument.den = (106885258984082936276358526765444126562500 : Nat) := N3.canonical hInt2 (-30393887591294125982246829239015083791099) (91342622352769154122121119615817966812807) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 321221818602024794925644149836133236813601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (321221818602024794925644149836133236813601 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 321221818602024794925644149836133236813601 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 106885258984082936276358526765444126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (106885258984082936276358526765444126562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 106885258984082936276358526765444126562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (106885258984082936276358526765444126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (213770517968165872552717053530888253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (321221818602024794925644149836133236813601 : Int) * 1 * (213770517968165872552717053530888253125000 : Int) = (321221818602024794925644149836133236813601 : Int) * 106885258984082936276358526765444126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082P03LogArgument / pow2z (1 : Int)) = N3.frac (321221818602024794925644149836133236813601) (213770517968165872552717053530888253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (213770517968165872552717053530888253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213770517968165872552717053530888253124999 rfl
  have hInt41 : (4 : Int) * 213770517968165872552717053530888253125000 < (321221818602024794925644149836133236813601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108583383933410894566064235384846697940802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G034082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G034082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 321221818602024794925644149836133236813601 : Int) - (Nat.log2 106885258984082936276358526765444126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G034082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G034082P03LogDown_exact : rdn (q11EdgeS003G034082P03LogArgument / pow2z q11EdgeS003G034082P03LogK) = q11EdgeS003G034082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G034082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P03LogArgument = N3.frac (321221818602024794925644149836133236813601) (106885258984082936276358526765444126562500) := rfl
  have hInt10 : (106885258984082936276358526765444126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (321221818602024794925644149836133236813601 : Int) * 1 * (427541035936331745105434107061776506250000 : Int) = (321221818602024794925644149836133236813601 : Int) * 106885258984082936276358526765444126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P03LogArgument / pow2z q11EdgeS003G034082P03LogK) = N3.frac (321221818602024794925644149836133236813601) (427541035936331745105434107061776506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (427541035936331745105434107061776506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826089415896 : Int) * 427541035936331745105434107061776506250000 ≤ (321221818602024794925644149836133236813601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64242239177165633479216034380029656181376 rfl
  have hInt18 : (321221818602024794925644149836133236813601 : Int) * 1099511627776 < ((826089415896 : Int)+1) * 427541035936331745105434107061776506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363298796759166111626218072681746850068623 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082P03LogArgument / pow2z q11EdgeS003G034082P03LogK)) = N3.frac (826089415896) 1099511627776 := root129_rdn_cert (826089415896 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P03LogDown = N3.frac (103261176987) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826089415896 : Int) * 137438953472 = (103261176987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082P03LogArgument / pow2z q11EdgeS003G034082P03LogK)) = q11EdgeS003G034082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P03LogUp_exact : rup (q11EdgeS003G034082P03LogArgument / pow2z q11EdgeS003G034082P03LogK) = q11EdgeS003G034082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G034082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P03LogArgument = N3.frac (321221818602024794925644149836133236813601) (106885258984082936276358526765444126562500) := rfl
  have hInt10 : (106885258984082936276358526765444126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (321221818602024794925644149836133236813601 : Int) * 1 * (427541035936331745105434107061776506250000 : Int) = (321221818602024794925644149836133236813601 : Int) * 106885258984082936276358526765444126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P03LogArgument / pow2z q11EdgeS003G034082P03LogK) = N3.frac (321221818602024794925644149836133236813601) (427541035936331745105434107061776506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (427541035936331745105434107061776506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826089415897 : Int)-1) * 427541035936331745105434107061776506250000 < (321221818602024794925644149836133236813601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64242239177165633479216034380029656181375 rfl
  have hInt18 : (321221818602024794925644149836133236813601 : Int) * 1099511627776 ≤ (826089415897 : Int) * 427541035936331745105434107061776506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363298796759166111626218072681746850068624 rfl
  have hBridge19 : (rup (q11EdgeS003G034082P03LogArgument / pow2z q11EdgeS003G034082P03LogK)) = N3.frac (826089415897) 1099511627776 := root129_rup_cert (826089415897 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P03LogUp = N3.frac (826089415897) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826089415897 : Int) * 1099511627776 = (826089415897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082P03LogArgument / pow2z q11EdgeS003G034082P03LogK)) = q11EdgeS003G034082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P03LogY_exact : logCoordinate q11EdgeS003G034082P03LogDown = q11EdgeS003G034082P03LogY := by
  have hBridge1 : q11EdgeS003G034082P03LogDown = N3.frac (103261176987) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((103261176987 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-34177776485 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082P03LogDown - (1 : Rat)) = N3.frac (-34177776485) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((103261176987 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (240700130459 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082P03LogDown + (1 : Rat)) = N3.frac (240700130459) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34177776485 : Int) * 137438953472 * (240700130459 : Int) = (-34177776485 : Int) * 137438953472 * (240700130459 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082P03LogDown - (1 : Rat)) / (q11EdgeS003G034082P03LogDown + (1 : Rat))) = N3.frac (-34177776485) (240700130459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082P03LogDown = ((q11EdgeS003G034082P03LogDown - (1 : Rat)) / (q11EdgeS003G034082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082P03LogDown = N3.frac (-34177776485) (240700130459) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hInt23 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34177776485 : Int) * 240700130459 = (-34177776485 : Int) * 240700130459 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082P03LogDown = q11EdgeS003G034082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082P03LogH0 : Rat := ((455450380592469031788431552005853897247854992964031935672758622087035086204962839030840803463127001336408086429683868 : Rat) / 452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893)
def q11EdgeS003G034082P03LogH1 : Rat := ((2634636882595843372765367946013948772564120728479090647236925072097311780589065937808803975911 : Rat) / 7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853)
def q11EdgeS003G034082P03LogH2 : Rat := ((136741182609625565094832097807425149824366524541875727025624951263713888 : Rat) / 673846835083210245408272042101348955208902109917634016792463997702850065)
def q11EdgeS003G034082P03LogH3 : Rat := ((337604853706730015857970042914490354653490135039 : Rat) / 2326154396429864808320964202923217507919001686373)
def q11EdgeS003G034082P03LogH4 : Rat := ((647815164481903385654516 : Rat) / 5735718727494982335517419)
def q11EdgeS003G034082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P03LogP1 : Rat := ((1168120405458618955225 : Rat) / 57936552802979619550681)
def q11EdgeS003G034082P03LogP2 : Rat := ((1364505281648808344646539078341670554800625 : Rat) / 3356644150692445610852762197580400444327563761)
def q11EdgeS003G034082P03LogP3 : Rat := ((1593906462850033057984665658428856410871472144676933745677015625 : Rat) / 194472391077405554230381541731991040464329613251842429088734198471241)
def q11EdgeS003G034082P03LogP4 : Rat := ((1861874663647493786675093569623146622693609286731656327907827890665266891233500390625 : Rat) / 11267059954377809518203682407688045593123240349280792082025042016751519274752717785520465121)
def q11EdgeS003G034082P03LogP5 : Rat := ((2174893787013040232327805792095696169704924372005473882441734398353055317736787657717824863793066884765625 : Rat) / 652774613981147104418509304122996640700627010073393964039048580930690119132471848860968306918850974411564152297401)
def q11EdgeS003G034082P03LogP6 : Rat := ((2540537812315103812793314779425239970600296728490511525801550844253055012451722272639422922743250872516814470367881406494140625 : Rat) / 37819510891363367421716546351485695450705286993546995921539497954818728632208179023619852304750614522627163484070598147111588621504080081)
theorem q11EdgeS003G034082P03LogH6_exact : hsum (q11EdgeS003G034082P03LogY ^ 2) 6 0 = q11EdgeS003G034082P03LogH6 := by
  have hBridge1 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hInt2 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34177776485 : Int) * (-34177776485 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 240700130459 * 240700130459 := rfl
  have hBridge6 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03LogY ^ 2) = (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) := pow_two q11EdgeS003G034082P03LogY
  have hBridge8 : (q11EdgeS003G034082P03LogY ^ 2) = N3.frac (1168120405458618955225) (57936552802979619550681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082P03LogH5_exact : hsum (q11EdgeS003G034082P03LogY ^ 2) 5 1 = q11EdgeS003G034082P03LogH5 := by
  have hBridge1 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hInt2 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34177776485 : Int) * (-34177776485 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 240700130459 * 240700130459 := rfl
  have hBridge6 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03LogY ^ 2) = (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) := pow_two q11EdgeS003G034082P03LogY
  have hBridge8 : (q11EdgeS003G034082P03LogY ^ 2) = N3.frac (1168120405458618955225) (57936552802979619550681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1168120405458618955225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57936552802979619550681 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH6)) = q11EdgeS003G034082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P03LogY ^ 2) 5 0 q11EdgeS003G034082P03LogH6 q11EdgeS003G034082P03LogH5 q11EdgeS003G034082P03LogH6_exact hBridge32
theorem q11EdgeS003G034082P03LogH4_exact : hsum (q11EdgeS003G034082P03LogY ^ 2) 4 2 = q11EdgeS003G034082P03LogH4 := by
  have hBridge1 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hInt2 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34177776485 : Int) * (-34177776485 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 240700130459 * 240700130459 := rfl
  have hBridge6 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03LogY ^ 2) = (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) := pow_two q11EdgeS003G034082P03LogY
  have hBridge8 : (q11EdgeS003G034082P03LogY ^ 2) = N3.frac (1168120405458618955225) (57936552802979619550681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P03LogH4 = N3.frac (647815164481903385654516) (5735718727494982335517419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637302080832775815057491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1168120405458618955225 : Int) * (1 : Int) * (637302080832775815057491 : Int) = (1168120405458618955225 : Int) * 57936552802979619550681 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH5) = N3.frac (1168120405458618955225) (637302080832775815057491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (637302080832775815057491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5735718727494982335517419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 637302080832775815057491 + (1168120405458618955225 : Int) * 9) * (5735718727494982335517419 : Int) = (647815164481903385654516 : Int) * 9 * 637302080832775815057491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH5)) = N3.frac (647815164481903385654516) (5735718727494982335517419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5735718727494982335517419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5735718727494982335517419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (647815164481903385654516 : Int) * 5735718727494982335517419 = (647815164481903385654516 : Int) * 5735718727494982335517419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH5)) = q11EdgeS003G034082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P03LogY ^ 2) 4 1 q11EdgeS003G034082P03LogH5 q11EdgeS003G034082P03LogH4 q11EdgeS003G034082P03LogH5_exact hBridge32
theorem q11EdgeS003G034082P03LogH3_exact : hsum (q11EdgeS003G034082P03LogY ^ 2) 3 3 = q11EdgeS003G034082P03LogH3 := by
  have hBridge1 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hInt2 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34177776485 : Int) * (-34177776485 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 240700130459 * 240700130459 := rfl
  have hBridge6 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03LogY ^ 2) = (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) := pow_two q11EdgeS003G034082P03LogY
  have hBridge8 : (q11EdgeS003G034082P03LogY ^ 2) = N3.frac (1168120405458618955225) (57936552802979619550681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P03LogH3 = N3.frac (337604853706730015857970042914490354653490135039) (2326154396429864808320964202923217507919001686373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P03LogH4 = N3.frac (647815164481903385654516) (5735718727494982335517419) := rfl
  have hInt19 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5735718727494982335517419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (332307770918552115474423457560459643988428812339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1168120405458618955225 : Int) * (647815164481903385654516 : Int) * (332307770918552115474423457560459643988428812339 : Int) = (756726112596842911935226479147244380723046100 : Int) * 57936552802979619550681 * 5735718727494982335517419 := rfl
  have hBridge23 : ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH4) = N3.frac (756726112596842911935226479147244380723046100) (332307770918552115474423457560459643988428812339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (332307770918552115474423457560459643988428812339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2326154396429864808320964202923217507919001686373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 332307770918552115474423457560459643988428812339 + (756726112596842911935226479147244380723046100 : Int) * 7) * (2326154396429864808320964202923217507919001686373 : Int) = (337604853706730015857970042914490354653490135039 : Int) * 7 * 332307770918552115474423457560459643988428812339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH4)) = N3.frac (337604853706730015857970042914490354653490135039) (2326154396429864808320964202923217507919001686373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2326154396429864808320964202923217507919001686373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2326154396429864808320964202923217507919001686373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (337604853706730015857970042914490354653490135039 : Int) * 2326154396429864808320964202923217507919001686373 = (337604853706730015857970042914490354653490135039 : Int) * 2326154396429864808320964202923217507919001686373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH4)) = q11EdgeS003G034082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P03LogY ^ 2) 3 2 q11EdgeS003G034082P03LogH4 q11EdgeS003G034082P03LogH3 q11EdgeS003G034082P03LogH4_exact hBridge32
theorem q11EdgeS003G034082P03LogH2_exact : hsum (q11EdgeS003G034082P03LogY ^ 2) 2 4 = q11EdgeS003G034082P03LogH2 := by
  have hBridge1 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hInt2 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34177776485 : Int) * (-34177776485 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 240700130459 * 240700130459 := rfl
  have hBridge6 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03LogY ^ 2) = (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) := pow_two q11EdgeS003G034082P03LogY
  have hBridge8 : (q11EdgeS003G034082P03LogY ^ 2) = N3.frac (1168120405458618955225) (57936552802979619550681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P03LogH2 = N3.frac (136741182609625565094832097807425149824366524541875727025624951263713888) (673846835083210245408272042101348955208902109917634016792463997702850065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P03LogH3 = N3.frac (337604853706730015857970042914490354653490135039) (2326154396429864808320964202923217507919001686373) := rfl
  have hInt19 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2326154396429864808320964202923217507919001686373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134769367016642049081654408420269791041780421983526803358492799540570013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1168120405458618955225 : Int) * (337604853706730015857970042914490354653490135039 : Int) * (134769367016642049081654408420269791041780421983526803358492799540570013 : Int) = (394363118596703202635537877431071756517220511669784733426430344628775 : Int) * 57936552802979619550681 * 2326154396429864808320964202923217507919001686373 := rfl
  have hBridge23 : ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH3) = N3.frac (394363118596703202635537877431071756517220511669784733426430344628775) (134769367016642049081654408420269791041780421983526803358492799540570013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134769367016642049081654408420269791041780421983526803358492799540570013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (673846835083210245408272042101348955208902109917634016792463997702850065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134769367016642049081654408420269791041780421983526803358492799540570013 + (394363118596703202635537877431071756517220511669784733426430344628775 : Int) * 5) * (673846835083210245408272042101348955208902109917634016792463997702850065 : Int) = (136741182609625565094832097807425149824366524541875727025624951263713888 : Int) * 5 * 134769367016642049081654408420269791041780421983526803358492799540570013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH3)) = N3.frac (136741182609625565094832097807425149824366524541875727025624951263713888) (673846835083210245408272042101348955208902109917634016792463997702850065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (673846835083210245408272042101348955208902109917634016792463997702850065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673846835083210245408272042101348955208902109917634016792463997702850065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136741182609625565094832097807425149824366524541875727025624951263713888 : Int) * 673846835083210245408272042101348955208902109917634016792463997702850065 = (136741182609625565094832097807425149824366524541875727025624951263713888 : Int) * 673846835083210245408272042101348955208902109917634016792463997702850065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH3)) = q11EdgeS003G034082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P03LogY ^ 2) 2 3 q11EdgeS003G034082P03LogH3 q11EdgeS003G034082P03LogH2 q11EdgeS003G034082P03LogH3_exact hBridge32
theorem q11EdgeS003G034082P03LogH1_exact : hsum (q11EdgeS003G034082P03LogY ^ 2) 1 5 = q11EdgeS003G034082P03LogH1 := by
  have hBridge1 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hInt2 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34177776485 : Int) * (-34177776485 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 240700130459 * 240700130459 := rfl
  have hBridge6 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03LogY ^ 2) = (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) := pow_two q11EdgeS003G034082P03LogY
  have hBridge8 : (q11EdgeS003G034082P03LogY ^ 2) = N3.frac (1168120405458618955225) (57936552802979619550681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P03LogH1 = N3.frac (2634636882595843372765367946013948772564120728479090647236925072097311780589065937808803975911) (7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P03LogH2 = N3.frac (136741182609625565094832097807425149824366524541875727025624951263713888) (673846835083210245408272042101348955208902109917634016792463997702850065) := rfl
  have hInt19 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (673846835083210245408272042101348955208902109917634016792463997702850065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1168120405458618955225 : Int) * (136741182609625565094832097807425149824366524541875727025624951263713888 : Int) * (7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853 : Int) = (31946033134569374060317309838010240552652207795227676289140366227710828121188129353576532960 : Int) * 57936552802979619550681 * 673846835083210245408272042101348955208902109917634016792463997702850065 := rfl
  have hBridge23 : ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH2) = N3.frac (31946033134569374060317309838010240552652207795227676289140366227710828121188129353576532960) (7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853 + (31946033134569374060317309838010240552652207795227676289140366227710828121188129353576532960 : Int) * 3) * (7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853 : Int) = (2634636882595843372765367946013948772564120728479090647236925072097311780589065937808803975911 : Int) * 3 * 7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH2)) = N3.frac (2634636882595843372765367946013948772564120728479090647236925072097311780589065937808803975911) (7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2634636882595843372765367946013948772564120728479090647236925072097311780589065937808803975911 : Int) * 7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853 = (2634636882595843372765367946013948772564120728479090647236925072097311780589065937808803975911 : Int) * 7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH2)) = q11EdgeS003G034082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P03LogY ^ 2) 1 4 q11EdgeS003G034082P03LogH2 q11EdgeS003G034082P03LogH1 q11EdgeS003G034082P03LogH2_exact hBridge32
theorem q11EdgeS003G034082P03LogH0_exact : hsum (q11EdgeS003G034082P03LogY ^ 2) 0 6 = q11EdgeS003G034082P03LogH0 := by
  have hBridge1 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hInt2 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34177776485 : Int) * (-34177776485 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 240700130459 * 240700130459 := rfl
  have hBridge6 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03LogY ^ 2) = (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) := pow_two q11EdgeS003G034082P03LogY
  have hBridge8 : (q11EdgeS003G034082P03LogY ^ 2) = N3.frac (1168120405458618955225) (57936552802979619550681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P03LogH0 = N3.frac (455450380592469031788431552005853897247854992964031935672758622087035086204962839030840803463127001336408086429683868) (452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P03LogH1 = N3.frac (2634636882595843372765367946013948772564120728479090647236925072097311780589065937808803975911) (7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853) := rfl
  have hInt19 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1168120405458618955225 : Int) * (2634636882595843372765367946013948772564120728479090647236925072097311780589065937808803975911 : Int) * (452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893 : Int) = (3077573103534088426404604248617225242320474983169918593697955502066833646159847770189766768363276069194128887584975 : Int) * 57936552802979619550681 * 7808072548383821996115151908527815596034405562051588912843354117608802857403633425365682328853 := rfl
  have hBridge23 : ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH1) = N3.frac (3077573103534088426404604248617225242320474983169918593697955502066833646159847770189766768363276069194128887584975) (452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893 + (3077573103534088426404604248617225242320474983169918593697955502066833646159847770189766768363276069194128887584975 : Int) * 1) * (452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893 : Int) = (455450380592469031788431552005853897247854992964031935672758622087035086204962839030840803463127001336408086429683868 : Int) * 1 * 452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH1)) = N3.frac (455450380592469031788431552005853897247854992964031935672758622087035086204962839030840803463127001336408086429683868) (452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (455450380592469031788431552005853897247854992964031935672758622087035086204962839030840803463127001336408086429683868 : Int) * 452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893 = (455450380592469031788431552005853897247854992964031935672758622087035086204962839030840803463127001336408086429683868 : Int) * 452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P03LogY ^ 2) * q11EdgeS003G034082P03LogH1)) = q11EdgeS003G034082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P03LogY ^ 2) 0 5 q11EdgeS003G034082P03LogH1 q11EdgeS003G034082P03LogH0 q11EdgeS003G034082P03LogH1_exact hBridge32
theorem q11EdgeS003G034082P03LogP0_exact : (q11EdgeS003G034082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P03LogP0 := by
  have hBridge1 : q11EdgeS003G034082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082P03LogP1_exact : (q11EdgeS003G034082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P03LogP1 := by
  have hBridge1 : q11EdgeS003G034082P03LogP1 = N3.frac (1168120405458618955225) (57936552802979619550681) := rfl
  have hBridge2 : q11EdgeS003G034082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hInt4 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34177776485 : Int) * (-34177776485 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 240700130459 * 240700130459 := rfl
  have hBridge8 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P03LogY ^ 2) = (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) := pow_two q11EdgeS003G034082P03LogY
  have hBridge10 : (q11EdgeS003G034082P03LogY ^ 2) = N3.frac (1168120405458618955225) (57936552802979619550681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1168120405458618955225 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 1 * 57936552802979619550681 := rfl
  have hBridge15 : (q11EdgeS003G034082P03LogP0 * (q11EdgeS003G034082P03LogY ^ 2)) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1168120405458618955225 : Int) * 57936552802979619550681 = (1168120405458618955225 : Int) * 57936552802979619550681 := rfl
  have hBridge19 : (q11EdgeS003G034082P03LogP0 * (q11EdgeS003G034082P03LogY ^ 2)) = q11EdgeS003G034082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P03LogY ^ 2) 0 q11EdgeS003G034082P03LogP0 q11EdgeS003G034082P03LogP1 q11EdgeS003G034082P03LogP0_exact hBridge19
theorem q11EdgeS003G034082P03LogP2_exact : (q11EdgeS003G034082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P03LogP2 := by
  have hBridge1 : q11EdgeS003G034082P03LogP2 = N3.frac (1364505281648808344646539078341670554800625) (3356644150692445610852762197580400444327563761) := rfl
  have hBridge2 : q11EdgeS003G034082P03LogP1 = N3.frac (1168120405458618955225) (57936552802979619550681) := rfl
  have hBridge3 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hInt4 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34177776485 : Int) * (-34177776485 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 240700130459 * 240700130459 := rfl
  have hBridge8 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P03LogY ^ 2) = (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) := pow_two q11EdgeS003G034082P03LogY
  have hBridge10 : (q11EdgeS003G034082P03LogY ^ 2) = N3.frac (1168120405458618955225) (57936552802979619550681) := hBridge9.trans hBridge8
  have hInt11 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3356644150692445610852762197580400444327563761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1168120405458618955225 : Int) * (1168120405458618955225 : Int) * (3356644150692445610852762197580400444327563761 : Int) = (1364505281648808344646539078341670554800625 : Int) * 57936552802979619550681 * 57936552802979619550681 := rfl
  have hBridge15 : (q11EdgeS003G034082P03LogP1 * (q11EdgeS003G034082P03LogY ^ 2)) = N3.frac (1364505281648808344646539078341670554800625) (3356644150692445610852762197580400444327563761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3356644150692445610852762197580400444327563761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3356644150692445610852762197580400444327563761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1364505281648808344646539078341670554800625 : Int) * 3356644150692445610852762197580400444327563761 = (1364505281648808344646539078341670554800625 : Int) * 3356644150692445610852762197580400444327563761 := rfl
  have hBridge19 : (q11EdgeS003G034082P03LogP1 * (q11EdgeS003G034082P03LogY ^ 2)) = q11EdgeS003G034082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P03LogY ^ 2) 1 q11EdgeS003G034082P03LogP1 q11EdgeS003G034082P03LogP2 q11EdgeS003G034082P03LogP1_exact hBridge19
theorem q11EdgeS003G034082P03LogP3_exact : (q11EdgeS003G034082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P03LogP3 := by
  have hBridge1 : q11EdgeS003G034082P03LogP3 = N3.frac (1593906462850033057984665658428856410871472144676933745677015625) (194472391077405554230381541731991040464329613251842429088734198471241) := rfl
  have hBridge2 : q11EdgeS003G034082P03LogP2 = N3.frac (1364505281648808344646539078341670554800625) (3356644150692445610852762197580400444327563761) := rfl
  have hBridge3 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hInt4 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34177776485 : Int) * (-34177776485 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 240700130459 * 240700130459 := rfl
  have hBridge8 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P03LogY ^ 2) = (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) := pow_two q11EdgeS003G034082P03LogY
  have hBridge10 : (q11EdgeS003G034082P03LogY ^ 2) = N3.frac (1168120405458618955225) (57936552802979619550681) := hBridge9.trans hBridge8
  have hInt11 : (3356644150692445610852762197580400444327563761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (194472391077405554230381541731991040464329613251842429088734198471241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1364505281648808344646539078341670554800625 : Int) * (1168120405458618955225 : Int) * (194472391077405554230381541731991040464329613251842429088734198471241 : Int) = (1593906462850033057984665658428856410871472144676933745677015625 : Int) * 3356644150692445610852762197580400444327563761 * 57936552802979619550681 := rfl
  have hBridge15 : (q11EdgeS003G034082P03LogP2 * (q11EdgeS003G034082P03LogY ^ 2)) = N3.frac (1593906462850033057984665658428856410871472144676933745677015625) (194472391077405554230381541731991040464329613251842429088734198471241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (194472391077405554230381541731991040464329613251842429088734198471241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (194472391077405554230381541731991040464329613251842429088734198471241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1593906462850033057984665658428856410871472144676933745677015625 : Int) * 194472391077405554230381541731991040464329613251842429088734198471241 = (1593906462850033057984665658428856410871472144676933745677015625 : Int) * 194472391077405554230381541731991040464329613251842429088734198471241 := rfl
  have hBridge19 : (q11EdgeS003G034082P03LogP2 * (q11EdgeS003G034082P03LogY ^ 2)) = q11EdgeS003G034082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P03LogY ^ 2) 2 q11EdgeS003G034082P03LogP2 q11EdgeS003G034082P03LogP3 q11EdgeS003G034082P03LogP2_exact hBridge19
theorem q11EdgeS003G034082P03LogP4_exact : (q11EdgeS003G034082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P03LogP4 := by
  have hBridge1 : q11EdgeS003G034082P03LogP4 = N3.frac (1861874663647493786675093569623146622693609286731656327907827890665266891233500390625) (11267059954377809518203682407688045593123240349280792082025042016751519274752717785520465121) := rfl
  have hBridge2 : q11EdgeS003G034082P03LogP3 = N3.frac (1593906462850033057984665658428856410871472144676933745677015625) (194472391077405554230381541731991040464329613251842429088734198471241) := rfl
  have hBridge3 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hInt4 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34177776485 : Int) * (-34177776485 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 240700130459 * 240700130459 := rfl
  have hBridge8 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P03LogY ^ 2) = (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) := pow_two q11EdgeS003G034082P03LogY
  have hBridge10 : (q11EdgeS003G034082P03LogY ^ 2) = N3.frac (1168120405458618955225) (57936552802979619550681) := hBridge9.trans hBridge8
  have hInt11 : (194472391077405554230381541731991040464329613251842429088734198471241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11267059954377809518203682407688045593123240349280792082025042016751519274752717785520465121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1593906462850033057984665658428856410871472144676933745677015625 : Int) * (1168120405458618955225 : Int) * (11267059954377809518203682407688045593123240349280792082025042016751519274752717785520465121 : Int) = (1861874663647493786675093569623146622693609286731656327907827890665266891233500390625 : Int) * 194472391077405554230381541731991040464329613251842429088734198471241 * 57936552802979619550681 := rfl
  have hBridge15 : (q11EdgeS003G034082P03LogP3 * (q11EdgeS003G034082P03LogY ^ 2)) = N3.frac (1861874663647493786675093569623146622693609286731656327907827890665266891233500390625) (11267059954377809518203682407688045593123240349280792082025042016751519274752717785520465121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11267059954377809518203682407688045593123240349280792082025042016751519274752717785520465121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11267059954377809518203682407688045593123240349280792082025042016751519274752717785520465121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1861874663647493786675093569623146622693609286731656327907827890665266891233500390625 : Int) * 11267059954377809518203682407688045593123240349280792082025042016751519274752717785520465121 = (1861874663647493786675093569623146622693609286731656327907827890665266891233500390625 : Int) * 11267059954377809518203682407688045593123240349280792082025042016751519274752717785520465121 := rfl
  have hBridge19 : (q11EdgeS003G034082P03LogP3 * (q11EdgeS003G034082P03LogY ^ 2)) = q11EdgeS003G034082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P03LogY ^ 2) 3 q11EdgeS003G034082P03LogP3 q11EdgeS003G034082P03LogP4 q11EdgeS003G034082P03LogP3_exact hBridge19
theorem q11EdgeS003G034082P03LogP5_exact : (q11EdgeS003G034082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P03LogP5 := by
  have hBridge1 : q11EdgeS003G034082P03LogP5 = N3.frac (2174893787013040232327805792095696169704924372005473882441734398353055317736787657717824863793066884765625) (652774613981147104418509304122996640700627010073393964039048580930690119132471848860968306918850974411564152297401) := rfl
  have hBridge2 : q11EdgeS003G034082P03LogP4 = N3.frac (1861874663647493786675093569623146622693609286731656327907827890665266891233500390625) (11267059954377809518203682407688045593123240349280792082025042016751519274752717785520465121) := rfl
  have hBridge3 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hInt4 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34177776485 : Int) * (-34177776485 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 240700130459 * 240700130459 := rfl
  have hBridge8 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P03LogY ^ 2) = (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) := pow_two q11EdgeS003G034082P03LogY
  have hBridge10 : (q11EdgeS003G034082P03LogY ^ 2) = N3.frac (1168120405458618955225) (57936552802979619550681) := hBridge9.trans hBridge8
  have hInt11 : (11267059954377809518203682407688045593123240349280792082025042016751519274752717785520465121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (652774613981147104418509304122996640700627010073393964039048580930690119132471848860968306918850974411564152297401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1861874663647493786675093569623146622693609286731656327907827890665266891233500390625 : Int) * (1168120405458618955225 : Int) * (652774613981147104418509304122996640700627010073393964039048580930690119132471848860968306918850974411564152297401 : Int) = (2174893787013040232327805792095696169704924372005473882441734398353055317736787657717824863793066884765625 : Int) * 11267059954377809518203682407688045593123240349280792082025042016751519274752717785520465121 * 57936552802979619550681 := rfl
  have hBridge15 : (q11EdgeS003G034082P03LogP4 * (q11EdgeS003G034082P03LogY ^ 2)) = N3.frac (2174893787013040232327805792095696169704924372005473882441734398353055317736787657717824863793066884765625) (652774613981147104418509304122996640700627010073393964039048580930690119132471848860968306918850974411564152297401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (652774613981147104418509304122996640700627010073393964039048580930690119132471848860968306918850974411564152297401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (652774613981147104418509304122996640700627010073393964039048580930690119132471848860968306918850974411564152297401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2174893787013040232327805792095696169704924372005473882441734398353055317736787657717824863793066884765625 : Int) * 652774613981147104418509304122996640700627010073393964039048580930690119132471848860968306918850974411564152297401 = (2174893787013040232327805792095696169704924372005473882441734398353055317736787657717824863793066884765625 : Int) * 652774613981147104418509304122996640700627010073393964039048580930690119132471848860968306918850974411564152297401 := rfl
  have hBridge19 : (q11EdgeS003G034082P03LogP4 * (q11EdgeS003G034082P03LogY ^ 2)) = q11EdgeS003G034082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P03LogY ^ 2) 4 q11EdgeS003G034082P03LogP4 q11EdgeS003G034082P03LogP5 q11EdgeS003G034082P03LogP4_exact hBridge19
theorem q11EdgeS003G034082P03LogP6_exact : (q11EdgeS003G034082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P03LogP6 := by
  have hBridge1 : q11EdgeS003G034082P03LogP6 = N3.frac (2540537812315103812793314779425239970600296728490511525801550844253055012451722272639422922743250872516814470367881406494140625) (37819510891363367421716546351485695450705286993546995921539497954818728632208179023619852304750614522627163484070598147111588621504080081) := rfl
  have hBridge2 : q11EdgeS003G034082P03LogP5 = N3.frac (2174893787013040232327805792095696169704924372005473882441734398353055317736787657717824863793066884765625) (652774613981147104418509304122996640700627010073393964039048580930690119132471848860968306918850974411564152297401) := rfl
  have hBridge3 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hInt4 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34177776485 : Int) * (-34177776485 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 240700130459 * 240700130459 := rfl
  have hBridge8 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P03LogY ^ 2) = (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) := pow_two q11EdgeS003G034082P03LogY
  have hBridge10 : (q11EdgeS003G034082P03LogY ^ 2) = N3.frac (1168120405458618955225) (57936552802979619550681) := hBridge9.trans hBridge8
  have hInt11 : (652774613981147104418509304122996640700627010073393964039048580930690119132471848860968306918850974411564152297401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37819510891363367421716546351485695450705286993546995921539497954818728632208179023619852304750614522627163484070598147111588621504080081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2174893787013040232327805792095696169704924372005473882441734398353055317736787657717824863793066884765625 : Int) * (1168120405458618955225 : Int) * (37819510891363367421716546351485695450705286993546995921539497954818728632208179023619852304750614522627163484070598147111588621504080081 : Int) = (2540537812315103812793314779425239970600296728490511525801550844253055012451722272639422922743250872516814470367881406494140625 : Int) * 652774613981147104418509304122996640700627010073393964039048580930690119132471848860968306918850974411564152297401 * 57936552802979619550681 := rfl
  have hBridge15 : (q11EdgeS003G034082P03LogP5 * (q11EdgeS003G034082P03LogY ^ 2)) = N3.frac (2540537812315103812793314779425239970600296728490511525801550844253055012451722272639422922743250872516814470367881406494140625) (37819510891363367421716546351485695450705286993546995921539497954818728632208179023619852304750614522627163484070598147111588621504080081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37819510891363367421716546351485695450705286993546995921539497954818728632208179023619852304750614522627163484070598147111588621504080081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37819510891363367421716546351485695450705286993546995921539497954818728632208179023619852304750614522627163484070598147111588621504080081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2540537812315103812793314779425239970600296728490511525801550844253055012451722272639422922743250872516814470367881406494140625 : Int) * 37819510891363367421716546351485695450705286993546995921539497954818728632208179023619852304750614522627163484070598147111588621504080081 = (2540537812315103812793314779425239970600296728490511525801550844253055012451722272639422922743250872516814470367881406494140625 : Int) * 37819510891363367421716546351485695450705286993546995921539497954818728632208179023619852304750614522627163484070598147111588621504080081 := rfl
  have hBridge19 : (q11EdgeS003G034082P03LogP5 * (q11EdgeS003G034082P03LogY ^ 2)) = q11EdgeS003G034082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P03LogY ^ 2) 5 q11EdgeS003G034082P03LogP5 q11EdgeS003G034082P03LogP6 q11EdgeS003G034082P03LogP5_exact hBridge19
def q11EdgeS003G034082P03LogPositive : QI := ⟨((1209876201431 : Rat) / 1099511627776), ((302469050369 : Rat) / 274877906944)⟩
theorem q11EdgeS003G034082P03LogPositive_exact : logPos q11EdgeS003G034082P03LogArgument q11EdgeS003G034082P03LogK = q11EdgeS003G034082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082P03LogArgument q11EdgeS003G034082P03LogK q11EdgeS003G034082P03LogDown q11EdgeS003G034082P03LogUp q11EdgeS003G034082P03LogY q11EdgeS003G034082P03LogH0 q11EdgeS003G034082P03LogP6 q11EdgeS003G034082P03LogPositive
    q11EdgeS003G034082P03LogDown_exact q11EdgeS003G034082P03LogUp_exact q11EdgeS003G034082P03LogY_exact q11EdgeS003G034082P03LogH0_exact q11EdgeS003G034082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P03LogDown = N3.frac (103261176987) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G034082P03LogUp = N3.frac (826089415897) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082P03LogY = N3.frac (-34177776485) (240700130459) := rfl
  have hBridge7 : q11EdgeS003G034082P03LogH0 = N3.frac (455450380592469031788431552005853897247854992964031935672758622087035086204962839030840803463127001336408086429683868) (452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893) := rfl
  have hBridge8 : q11EdgeS003G034082P03LogP6 = N3.frac (2540537812315103812793314779425239970600296728490511525801550844253055012451722272639422922743250872516814470367881406494140625) (37819510891363367421716546351485695450705286993546995921539497954818728632208179023619852304750614522627163484070598147111588621504080081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (103261176987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103261176986 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (240700130459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240700130458 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34177776485 : Int) * 1 < (0 : Int) * 240700130459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34177776484 rfl
  have hBridge16 : q11EdgeS003G034082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G034082P03LogY) = N3.frac (34177776485) (240700130459) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34177776485) (240700130459))
  have hInt18 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108886193778690733066203662391840444413071151648021168776207788564177360399277140565318141405703224833999234215848890529779481887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34177776485 : Int) * (455450380592469031788431552005853897247854992964031935672758622087035086204962839030840803463127001336408086429683868 : Int) * (108886193778690733066203662391840444413071151648021168776207788564177360399277140565318141405703224833999234215848890529779481887 : Int) = (-15566281307897588442749373393177727911703344595215931141825442289047269392665926810127111002380568590844051870740296909714243980 : Int) * 240700130459 * 452372807488934943362026947757236672005534517980862017079060666584968252558802991260651036694763725267213957542098893 := rfl
  have hBridge22 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogH0) = N3.frac (-15566281307897588442749373393177727911703344595215931141825442289047269392665926810127111002380568590844051870740296909714243980) (108886193778690733066203662391840444413071151648021168776207788564177360399277140565318141405703224833999234215848890529779481887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (108886193778690733066203662391840444413071151648021168776207788564177360399277140565318141405703224833999234215848890529779481887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108886193778690733066203662391840444413071151648021168776207788564177360399277140565318141405703224833999234215848890529779481887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15566281307897588442749373393177727911703344595215931141825442289047269392665926810127111002380568590844051870740296909714243980 : Int) * (108886193778690733066203662391840444413071151648021168776207788564177360399277140565318141405703224833999234215848890529779481887 : Int) = (-31132562615795176885498746786355455823406689190431862283650884578094538785331853620254222004761137181688103741480593819428487960 : Int) * 1 * 108886193778690733066203662391840444413071151648021168776207788564177360399277140565318141405703224833999234215848890529779481887 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogH0)) = N3.frac (-31132562615795176885498746786355455823406689190431862283650884578094538785331853620254222004761137181688103741480593819428487960) (108886193778690733066203662391840444413071151648021168776207788564177360399277140565318141405703224833999234215848890529779481887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37819510891363367421716546351485695450705286993546995921539497954818728632208179023619852304750614522627163484070598147111588621504080081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9103161205446733914780723176521527363457105382907797809462098085846231669469027320232125692175784741056778258032913942375923055226772048297483287179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34177776485 : Int) * (2540537812315103812793314779425239970600296728490511525801550844253055012451722272639422922743250872516814470367881406494140625 : Int) * (9103161205446733914780723176521527363457105382907797809462098085846231669469027320232125692175784741056778258032913942375923055226772048297483287179 : Int) = (86829933500996498503221196033442928482664912861025434372161715221243960993983855687566427652904251363160914372447106434144165743408203125 : Int) * 240700130459 * 37819510891363367421716546351485695450705286993546995921539497954818728632208179023619852304750614522627163484070598147111588621504080081 := rfl
  have hBridge32 : ((-q11EdgeS003G034082P03LogY) * q11EdgeS003G034082P03LogP6) = N3.frac (86829933500996498503221196033442928482664912861025434372161715221243960993983855687566427652904251363160914372447106434144165743408203125) (9103161205446733914780723176521527363457105382907797809462098085846231669469027320232125692175784741056778258032913942375923055226772048297483287179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (240700130459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34177776485 : Int) * (-34177776485 : Int) * (57936552802979619550681 : Int) = (1168120405458618955225 : Int) * 240700130459 * 240700130459 := rfl
  have hBridge37 : (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) = N3.frac (1168120405458618955225) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G034082P03LogY ^ 2) = (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogY) := pow_two q11EdgeS003G034082P03LogY
  have hBridge39 : (q11EdgeS003G034082P03LogY ^ 2) = N3.frac (1168120405458618955225) (57936552802979619550681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57936552802979619550681 - (1168120405458618955225 : Int) * 1) * (57936552802979619550681 : Int) = (56768432397521000595456 : Int) * 1 * 57936552802979619550681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G034082P03LogY ^ 2)) = N3.frac (56768432397521000595456) (57936552802979619550681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9103161205446733914780723176521527363457105382907797809462098085846231669469027320232125692175784741056778258032913942375923055226772048297483287179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57936552802979619550681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8919622699204872483455686015204281168613828109980632896010669223357676064057417942119115407408152717703070221854430152651580539709058531749636603904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56768432397521000595456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (86829933500996498503221196033442928482664912861025434372161715221243960993983855687566427652904251363160914372447106434144165743408203125 : Int) * 57936552802979619550681 * (8919622699204872483455686015204281168613828109980632896010669223357676064057417942119115407408152717703070221854430152651580539709058531749636603904 : Int) = (86829933500996498503221196033442928482664912861025434372161715221243960993983855687566427652904251363160914372447106434144165743408203125 : Int) * 9103161205446733914780723176521527363457105382907797809462098085846231669469027320232125692175784741056778258032913942375923055226772048297483287179 * (56768432397521000595456 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G034082P03LogY) * q11EdgeS003G034082P03LogP6) / ((1 : Rat) - (q11EdgeS003G034082P03LogY ^ 2))) = N3.frac (86829933500996498503221196033442928482664912861025434372161715221243960993983855687566427652904251363160914372447106434144165743408203125) (8919622699204872483455686015204281168613828109980632896010669223357676064057417942119115407408152717703070221854430152651580539709058531749636603904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8919622699204872483455686015204281168613828109980632896010669223357676064057417942119115407408152717703070221854430152651580539709058531749636603904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4459811349602436241727843007602140584306914054990316448005334611678838032028708971059557703704076358851535110927215076325790269854529265874818301952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (86829933500996498503221196033442928482664912861025434372161715221243960993983855687566427652904251363160914372447106434144165743408203125 : Int) * (4459811349602436241727843007602140584306914054990316448005334611678838032028708971059557703704076358851535110927215076325790269854529265874818301952 : Int) = (86829933500996498503221196033442928482664912861025434372161715221243960993983855687566427652904251363160914372447106434144165743408203125 : Int) * 1 * 8919622699204872483455686015204281168613828109980632896010669223357676064057417942119115407408152717703070221854430152651580539709058531749636603904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G034082P03LogY) * q11EdgeS003G034082P03LogP6) / ((1 : Rat) - (q11EdgeS003G034082P03LogY ^ 2)))) = N3.frac (86829933500996498503221196033442928482664912861025434372161715221243960993983855687566427652904251363160914372447106434144165743408203125) (4459811349602436241727843007602140584306914054990316448005334611678838032028708971059557703704076358851535110927215076325790269854529265874818301952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G034082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G034082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G034082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G034082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826089415897 : Int) * 137438953472 - (103261176987 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G034082P03LogUp - q11EdgeS003G034082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826089415896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (103261176987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (826089415896 : Int) = (1 : Int) * 1099511627776 * (103261176987 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G034082P03LogUp - q11EdgeS003G034082P03LogDown) / q11EdgeS003G034082P03LogDown) = N3.frac (1) (826089415896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (108886193778690733066203662391840444413071151648021168776207788564177360399277140565318141405703224833999234215848890529779481887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4459811349602436241727843007602140584306914054990316448005334611678838032028708971059557703704076358851535110927215076325790269854529265874818301952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31132562615795176885498746786355455823406689190431862283650884578094538785331853620254222004761137181688103741480593819428487960 : Int) * 4459811349602436241727843007602140584306914054990316448005334611678838032028708971059557703704076358851535110927215076325790269854529265874818301952 - (86829933500996498503221196033442928482664912861025434372161715221243960993983855687566427652904251363160914372447106434144165743408203125 : Int) * 108886193778690733066203662391840444413071151648021168776207788564177360399277140565318141405703224833999234215848890529779481887) * (1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912 : Int) = (-294557796056117392486062375933863828038794577220277431726716508398033821374243056571797119751466029320834681085902014325739454052983828234855582706835 : Int) * 108886193778690733066203662391840444413071151648021168776207788564177360399277140565318141405703224833999234215848890529779481887 * 4459811349602436241727843007602140584306914054990316448005334611678838032028708971059557703704076358851535110927215076325790269854529265874818301952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P03LogY) * q11EdgeS003G034082P03LogP6) / ((1 : Rat) - (q11EdgeS003G034082P03LogY ^ 2))))) = N3.frac (-294557796056117392486062375933863828038794577220277431726716508398033821374243056571797119751466029320834681085902014325739454052983828234855582706835) (1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G034082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (491245470885354410094800822618529546248863767005330610031715533875375549983325849683169283654995746085502915680020657840374733131597643097440256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-294557796056117392486062375933863828038794577220277431726716508398033821374243056571797119751466029320834681085902014325739454052983828234855582706835 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912) * (491245470885354410094800822618529546248863767005330610031715533875375549983325849683169283654995746085502915680020657840374733131597643097440256000000000000000000000 : Int) = (540554723816077541433425342608142807473810704453688403009311367725311834481803400899393166638293082824690420487467180991476195086587767612495811908678208040927522129 : Int) * 1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P03LogY) * q11EdgeS003G034082P03LogP6) / ((1 : Rat) - (q11EdgeS003G034082P03LogY ^ 2))))) + ((q11EdgeS003G034082P03LogK : Rat) * L2.lo)) = N3.frac (540554723816077541433425342608142807473810704453688403009311367725311834481803400899393166638293082824690420487467180991476195086587767612495811908678208040927522129) (491245470885354410094800822618529546248863767005330610031715533875375549983325849683169283654995746085502915680020657840374733131597643097440256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (108886193778690733066203662391840444413071151648021168776207788564177360399277140565318141405703224833999234215848890529779481887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4459811349602436241727843007602140584306914054990316448005334611678838032028708971059557703704076358851535110927215076325790269854529265874818301952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31132562615795176885498746786355455823406689190431862283650884578094538785331853620254222004761137181688103741480593819428487960 : Int) * 4459811349602436241727843007602140584306914054990316448005334611678838032028708971059557703704076358851535110927215076325790269854529265874818301952 + (86829933500996498503221196033442928482664912861025434372161715221243960993983855687566427652904251363160914372447106434144165743408203125 : Int) * 108886193778690733066203662391840444413071151648021168776207788564177360399277140565318141405703224833999234215848890529779481887) * (1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912 : Int) = (-294557796016001963208601993625375635471343944261286241984922757718095108942028346592576578423810339745192916956121671885668890880409223661400992863085 : Int) * 108886193778690733066203662391840444413071151648021168776207788564177360399277140565318141405703224833999234215848890529779481887 * 4459811349602436241727843007602140584306914054990316448005334611678838032028708971059557703704076358851535110927215076325790269854529265874818301952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P03LogY) * q11EdgeS003G034082P03LogP6) / ((1 : Rat) - (q11EdgeS003G034082P03LogY ^ 2))))) = N3.frac (-294557796016001963208601993625375635471343944261286241984922757718095108942028346592576578423810339745192916956121671885668890880409223661400992863085) (1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826089415896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-294557796016001963208601993625375635471343944261286241984922757718095108942028346592576578423810339745192916956121671885668890880409223661400992863085 : Int) * 826089415896 + (1 : Int) * 1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912) * (1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912 : Int) = (-294557796014754862831894272664795340717081598005274917954924604590069752155938681099087242901761176094064920106671640579412583707867125024610354549613 : Int) * 1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912 * 826089415896 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P03LogY) * q11EdgeS003G034082P03LogP6) / ((1 : Rat) - (q11EdgeS003G034082P03LogY ^ 2))))) + ((q11EdgeS003G034082P03LogUp - q11EdgeS003G034082P03LogDown) / q11EdgeS003G034082P03LogDown)) = N3.frac (-294557796014754862831894272664795340717081598005274917954924604590069752155938681099087242901761176094064920106671640579412583707867125024610354549613) (1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G034082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (491245470885354410094800822618529546248863767005330610031715533875375549983325849683169283654995746085502915680020657840374733131597643097440256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-294557796014754862831894272664795340717081598005274917954924604590069752155938681099087242901761176094064920106671640579412583707867125024610354549613 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912) * (491245470885354410094800822618529546248863767005330610031715533875375549983325849683169283654995746085502915680020657840374733131597643097440256000000000000000000000 : Int) = (540554723835800732530793838602989539072374491286743280634653592848416690695031073506483878241697183610613079712140288627029688379570382404131202792073780951634121391 : Int) * 1030216421758162771839131734756094474974897146702763099489232295297811585398631772314757829555641638894704610624186682631257552336396260417083027750912 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P03LogY) * q11EdgeS003G034082P03LogP6) / ((1 : Rat) - (q11EdgeS003G034082P03LogY ^ 2))))) + ((q11EdgeS003G034082P03LogUp - q11EdgeS003G034082P03LogDown) / q11EdgeS003G034082P03LogDown)) + ((q11EdgeS003G034082P03LogK : Rat) * L2.hi)) = N3.frac (540554723835800732530793838602989539072374491286743280634653592848416690695031073506483878241697183610613079712140288627029688379570382404131202792073780951634121391) (491245470885354410094800822618529546248863767005330610031715533875375549983325849683169283654995746085502915680020657840374733131597643097440256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (491245470885354410094800822618529546248863767005330610031715533875375549983325849683169283654995746085502915680020657840374733131597643097440256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1209876201431 : Int) * 491245470885354410094800822618529546248863767005330610031715533875375549983325849683169283654995746085502915680020657840374733131597643097440256000000000000000000000 ≤ (540554723816077541433425342608142807473810704453688403009311367725311834481803400899393166638293082824690420487467180991476195086587767612495811908678208040927522129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66033845220162914209033387380856719349360006379866250982952605885588372321135299237236110344496913230457811793646773961350162101809420949295647658991884895051055104 rfl
  have hInt115 : (540554723816077541433425342608142807473810704453688403009311367725311834481803400899393166638293082824690420487467180991476195086587767612495811908678208040927522129 : Int) * 1099511627776 < ((1209876201431 : Int)+1) * 491245470885354410094800822618529546248863767005330610031715533875375549983325849683169283654995746085502915680020657840374733131597643097440256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425211625665191495885767435237672826899503760625464359048762927989787177662190550445933173310498832855045103886373883879024571029788222148144608341008115104948944895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P03LogY) * q11EdgeS003G034082P03LogP6) / ((1 : Rat) - (q11EdgeS003G034082P03LogY ^ 2))))) + ((q11EdgeS003G034082P03LogK : Rat) * L2.lo))) = N3.frac (1209876201431) 1099511627776 := root129_rdn_cert (1209876201431 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (491245470885354410094800822618529546248863767005330610031715533875375549983325849683169283654995746085502915680020657840374733131597643097440256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1209876201476 : Int)-1) * 491245470885354410094800822618529546248863767005330610031715533875375549983325849683169283654995746085502915680020657840374733131597643097440256000000000000000000000 < (540554723835800732530793838602989539072374491286743280634653592848416690695031073506483878241697183610613079712140288627029688379570382404131202792073780951634121391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137111074669315611432663559735800528978198718721830823758331557505449824165111907926801427368068035631200199732613810275275171931316823954221364822095137801991356415 rfl
  have hInt119 : (540554723835800732530793838602989539072374491286743280634653592848416690695031073506483878241697183610613079712140288627029688379570382404131202792073780951634121391 : Int) * 1099511627776 ≤ (1209876201476 : Int) * 491245470885354410094800822618529546248863767005330610031715533875375549983325849683169283654995746085502915680020657840374733131597643097440256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354134396216038798662137262882729017270665048283499786273383976369925725818213941756367856286927710454302715947406847565099561200280819143218891177904862198008643584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P03LogY) * q11EdgeS003G034082P03LogP6) / ((1 : Rat) - (q11EdgeS003G034082P03LogY ^ 2))))) + ((q11EdgeS003G034082P03LogUp - q11EdgeS003G034082P03LogDown) / q11EdgeS003G034082P03LogDown)) + ((q11EdgeS003G034082P03LogK : Rat) * L2.hi))) = N3.frac (1209876201476) 1099511627776 := root129_rup_cert (1209876201476 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G034082P03LogPositive.lo = N3.frac (1209876201431) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G034082P03LogPositive.hi = N3.frac (302469050369) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1209876201431 : Int) * 1099511627776 = (1209876201431 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P03LogY) * q11EdgeS003G034082P03LogP6) / ((1 : Rat) - (q11EdgeS003G034082P03LogY ^ 2))))) + ((q11EdgeS003G034082P03LogK : Rat) * L2.lo))) = q11EdgeS003G034082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1209876201476 : Int) * 274877906944 = (302469050369 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G034082P03LogY * q11EdgeS003G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P03LogY) * q11EdgeS003G034082P03LogP6) / ((1 : Rat) - (q11EdgeS003G034082P03LogY ^ 2))))) + ((q11EdgeS003G034082P03LogUp - q11EdgeS003G034082P03LogDown) / q11EdgeS003G034082P03LogDown)) + ((q11EdgeS003G034082P03LogK : Rat) * L2.hi))) = q11EdgeS003G034082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G034082P03LogValue : QI := ⟨((1209876201431 : Rat) / 1099511627776), ((302469050369 : Rat) / 274877906944)⟩
theorem q11EdgeS003G034082P03LogValue_exact : logI q11EdgeS003G034082P03LogArgument = q11EdgeS003G034082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082P03LogArgument q11EdgeS003G034082P03LogK q11EdgeS003G034082P03LogPositive q11EdgeS003G034082P03LogValue q11EdgeS003G034082P03LogK_exact q11EdgeS003G034082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P03LogArgument = N3.frac (321221818602024794925644149836133236813601) (106885258984082936276358526765444126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106885258984082936276358526765444126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106885258984082936276358526765444126562499 rfl
  have hInt7 : (0 : Int) * 106885258984082936276358526765444126562500 < (321221818602024794925644149836133236813601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321221818602024794925644149836133236813600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P03LogPositive.lo = N3.frac (1209876201431) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G034082P03LogPositive.hi = N3.frac (302469050369) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G034082P03LogValue.lo = N3.frac (1209876201431) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G034082P03LogValue.hi = N3.frac (302469050369) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1209876201431 : Int) * 1099511627776 = (1209876201431 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G034082P03LogPositive.lo = q11EdgeS003G034082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (302469050369 : Int) * 274877906944 = (302469050369 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G034082P03LogPositive.hi = q11EdgeS003G034082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082P03AtanMagnitude : Rat := ((545498952452453005551 : Rat) / 153794380506250000000)
def q11EdgeS003G034082P03AtanReduced : Rat := ((153794380506250000000 : Rat) / 545498952452453005551)
def q11EdgeS003G034082P03AtanRatio : Rat := ((69678569572546994449 : Rat) / 2335790190316062022204)
def q11EdgeS003G034082P03AtanDown : Rat := ((16399674459 : Rat) / 549755813888)
def q11EdgeS003G034082P03AtanUp : Rat := ((32799348919 : Rat) / 1099511627776)
def q11EdgeS003G034082P03AtanIndex : Nat := 1
theorem q11EdgeS003G034082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082P03AtanArgument = q11EdgeS003G034082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082P03AtanArgument = N3.frac (545498952452453005551) (153794380506250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (153794380506250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153794380506249999999 rfl
  have hInt5 : (0 : Int) * 153794380506250000000 ≤ (545498952452453005551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545498952452453005551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082P03AtanMagnitude = N3.frac (545498952452453005551) (153794380506250000000) := rfl
  have hInt8 : (153794380506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (153794380506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (545498952452453005551 : Int) * 153794380506250000000 = (545498952452453005551 : Int) * 153794380506250000000 := rfl
  have hBridge11 : q11EdgeS003G034082P03AtanArgument = q11EdgeS003G034082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082P03AtanMagnitude = q11EdgeS003G034082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G034082P03AtanMagnitude = N3.frac (545498952452453005551) (153794380506250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (153794380506250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153794380506249999999 rfl
  have hInt5 : (1 : Int) * 153794380506250000000 < (545498952452453005551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391704571946203005550 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (153794380506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (545498952452453005551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (545498952452453005551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 153794380506250000000 * (545498952452453005551 : Int) = (153794380506250000000 : Int) * 1 * (545498952452453005551 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082P03AtanMagnitude) = N3.frac (153794380506250000000) (545498952452453005551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082P03AtanReduced = N3.frac (153794380506250000000) (545498952452453005551) := rfl
  have hInt14 : (545498952452453005551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (545498952452453005551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (153794380506250000000 : Int) * 545498952452453005551 = (153794380506250000000 : Int) * 545498952452453005551 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082P03AtanMagnitude) = q11EdgeS003G034082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082P03AtanIndex_exact : atIdx q11EdgeS003G034082P03AtanReduced = q11EdgeS003G034082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G034082P03AtanReduced = N3.frac (153794380506250000000) (545498952452453005551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (545498952452453005551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545498952452453005550 rfl
  have hInt12 : (1 : Int) * 545498952452453005551 ≤ (153794380506250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 684856091597546994449 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (545498952452453005551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545498952452453005550 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (153794380506250000000 : Int) * 8 < (3 : Int) * 545498952452453005551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406141813307359016652 rfl
  have hBridge25 : q11EdgeS003G034082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G034082P03AtanIndex]
theorem q11EdgeS003G034082P03AtanRatio_exact : (q11EdgeS003G034082P03AtanReduced - (q11EdgeS003G034082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082P03AtanReduced * ((q11EdgeS003G034082P03AtanIndex : Rat) / 4)) = q11EdgeS003G034082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G034082P03AtanReduced = N3.frac (153794380506250000000) (545498952452453005551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G034082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G034082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G034082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (545498952452453005551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2181995809809812022204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((153794380506250000000 : Int) * 4 - (1 : Int) * 545498952452453005551) * (2181995809809812022204 : Int) = (69678569572546994449 : Int) * 545498952452453005551 * 4 := rfl
  have hBridge16 : (q11EdgeS003G034082P03AtanReduced - ((q11EdgeS003G034082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (69678569572546994449) (2181995809809812022204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (545498952452453005551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (545498952452453005551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153794380506250000000 : Int) * (1 : Int) * (545498952452453005551 : Int) = (38448595126562500000 : Int) * 545498952452453005551 * 4 := rfl
  have hBridge22 : (q11EdgeS003G034082P03AtanReduced * ((q11EdgeS003G034082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (38448595126562500000) (545498952452453005551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (545498952452453005551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (545498952452453005551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 545498952452453005551 + (38448595126562500000 : Int) * 1) * (545498952452453005551 : Int) = (583947547579015505551 : Int) * 1 * 545498952452453005551 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082P03AtanReduced * ((q11EdgeS003G034082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (583947547579015505551) (545498952452453005551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2181995809809812022204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (545498952452453005551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2335790190316062022204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (583947547579015505551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (69678569572546994449 : Int) * 545498952452453005551 * (2335790190316062022204 : Int) = (69678569572546994449 : Int) * 2181995809809812022204 * (583947547579015505551 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082P03AtanReduced - ((q11EdgeS003G034082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P03AtanReduced * ((q11EdgeS003G034082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (69678569572546994449) (2335790190316062022204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082P03AtanRatio = N3.frac (69678569572546994449) (2335790190316062022204) := rfl
  have hInt35 : (2335790190316062022204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2335790190316062022204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (69678569572546994449 : Int) * 2335790190316062022204 = (69678569572546994449 : Int) * 2335790190316062022204 := rfl
  have hBridge38 : ((q11EdgeS003G034082P03AtanReduced - ((q11EdgeS003G034082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P03AtanReduced * ((q11EdgeS003G034082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082P03AtanDown_exact : rdn q11EdgeS003G034082P03AtanRatio = q11EdgeS003G034082P03AtanDown := by
  have hBridge1 : q11EdgeS003G034082P03AtanRatio = N3.frac (69678569572546994449) (2335790190316062022204) := rfl
  have hInt2 : 0 < (2335790190316062022204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32799348918 : Int) * 2335790190316062022204 ≤ (69678569572546994449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 396267422878766840152 rfl
  have hInt4 : (69678569572546994449 : Int) * 1099511627776 < ((32799348918 : Int)+1) * 2335790190316062022204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1939522767437295182051 rfl
  have hBridge5 : (rdn q11EdgeS003G034082P03AtanRatio) = N3.frac (32799348918) 1099511627776 := root129_rdn_cert (32799348918 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32799348918 : Int) * 549755813888 = (16399674459 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082P03AtanRatio) = q11EdgeS003G034082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082P03AtanUp_exact : rup q11EdgeS003G034082P03AtanRatio = q11EdgeS003G034082P03AtanUp := by
  have hBridge1 : q11EdgeS003G034082P03AtanRatio = N3.frac (69678569572546994449) (2335790190316062022204) := rfl
  have hInt2 : 0 < (2335790190316062022204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32799348919 : Int)-1) * 2335790190316062022204 < (69678569572546994449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396267422878766840151 rfl
  have hInt4 : (69678569572546994449 : Int) * 1099511627776 ≤ (32799348919 : Int) * 2335790190316062022204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1939522767437295182052 rfl
  have hBridge5 : (rup q11EdgeS003G034082P03AtanRatio) = N3.frac (32799348919) 1099511627776 := root129_rup_cert (32799348919 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P03AtanUp = N3.frac (32799348919) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32799348919 : Int) * 1099511627776 = (32799348919 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082P03AtanRatio) = q11EdgeS003G034082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082P03AtanH0 : Rat := ((138653943171479122624027932096789393100330579504076223439580270075866469906706085512106905314199460287504956659356396259 : Rat) / (55 * 2 ^ 390))
def q11EdgeS003G034082P03AtanH1 : Rat := ((458658599342651248393698025119835459968099394596715100335518043546670932339402926384838958640943 : Rat) / (165 * 2 ^ 312))
def q11EdgeS003G034082P03AtanH2 : Rat := ((303483947374718805526160626986332943322162062220612403701264630515408659 : Rat) / (55 * 2 ^ 234))
def q11EdgeS003G034082P03AtanH3 : Rat := ((1004087444138447525432986531481240000203386849431 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G034082P03AtanH4 : Rat := ((3322125460038979637957855 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G034082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P03AtanP1 : Rat := ((268949322361176942681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G034082P03AtanP2 : Rat := ((72333737998536271842624408488394359467761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G034082P03AtanP3 : Rat := ((19454109818557245647481332080807698084702941231253224364407241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G034082P03AtanP4 : Rat := ((5232169652840890141924484892127681421228963046873707591113665780900548739198353121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G034082P03AtanP5 : Rat := ((1407188482610271816348455834539860690585976079028379679214045839589418183539460491948424365073014457401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G034082P03AtanP6 : Rat := ((378462388832485429167719221521555706382013333816397292080865335006291380172903271405686051756787847726436793182605293232081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G034082P03AtanH6_exact : hsum (-q11EdgeS003G034082P03AtanDown ^ 2) 6 0 = q11EdgeS003G034082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16399674459 : Int) * (16399674459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (268949322361176942681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03AtanDown ^ 2) = (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) := pow_two q11EdgeS003G034082P03AtanDown
  have hBridge8 : (q11EdgeS003G034082P03AtanDown ^ 2) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P03AtanDown ^ 2)) = N3.frac (-268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082P03AtanH5_exact : hsum (-q11EdgeS003G034082P03AtanDown ^ 2) 5 1 = q11EdgeS003G034082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16399674459 : Int) * (16399674459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (268949322361176942681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03AtanDown ^ 2) = (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) := pow_two q11EdgeS003G034082P03AtanDown
  have hBridge8 : (q11EdgeS003G034082P03AtanDown ^ 2) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P03AtanDown ^ 2)) = N3.frac (-268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-268949322361176942681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH6)) = q11EdgeS003G034082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P03AtanDown ^ 2) 5 0 q11EdgeS003G034082P03AtanH6 q11EdgeS003G034082P03AtanH5 q11EdgeS003G034082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_34d0647666be2696 : q11EdgeS003G034082P03AtanH4 = N3.frac (3322125460038979637957855) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P03AtanH4_exact : hsum (-q11EdgeS003G034082P03AtanDown ^ 2) 4 2 = q11EdgeS003G034082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16399674459 : Int) * (16399674459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (268949322361176942681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03AtanDown ^ 2) = (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) := pow_two q11EdgeS003G034082P03AtanDown
  have hBridge8 : (q11EdgeS003G034082P03AtanDown ^ 2) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P03AtanDown ^ 2)) = N3.frac (-268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P03AtanH4 = N3.frac (3322125460038979637957855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_34d0647666be2696
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-268949322361176942681 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-268949322361176942681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH5) = N3.frac (-268949322361176942681) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-268949322361176942681 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322125460038979637957855 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH5)) = N3.frac (3322125460038979637957855) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322125460038979637957855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322125460038979637957855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH5)) = q11EdgeS003G034082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P03AtanDown ^ 2) 4 1 q11EdgeS003G034082P03AtanH5 q11EdgeS003G034082P03AtanH4 q11EdgeS003G034082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cac24a2151b2800b : q11EdgeS003G034082P03AtanH3 = N3.frac (1004087444138447525432986531481240000203386849431) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P03AtanH3_exact : hsum (-q11EdgeS003G034082P03AtanDown ^ 2) 3 3 = q11EdgeS003G034082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16399674459 : Int) * (16399674459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (268949322361176942681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03AtanDown ^ 2) = (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) := pow_two q11EdgeS003G034082P03AtanDown
  have hBridge8 : (q11EdgeS003G034082P03AtanDown ^ 2) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P03AtanDown ^ 2)) = N3.frac (-268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P03AtanH3 = N3.frac (1004087444138447525432986531481240000203386849431) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cac24a2151b2800b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P03AtanH4 = N3.frac (3322125460038979637957855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_34d0647666be2696
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-268949322361176942681 : Int) * (3322125460038979637957855 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-99275932364032976006684430172082258580967695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH4) = N3.frac (-99275932364032976006684430172082258580967695) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-99275932364032976006684430172082258580967695 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004087444138447525432986531481240000203386849431 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH4)) = N3.frac (1004087444138447525432986531481240000203386849431) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004087444138447525432986531481240000203386849431 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004087444138447525432986531481240000203386849431 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH4)) = q11EdgeS003G034082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P03AtanDown ^ 2) 3 2 q11EdgeS003G034082P03AtanH4 q11EdgeS003G034082P03AtanH3 q11EdgeS003G034082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_730625045e0db846 : q11EdgeS003G034082P03AtanH2 = N3.frac (303483947374718805526160626986332943322162062220612403701264630515408659) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P03AtanH2_exact : hsum (-q11EdgeS003G034082P03AtanDown ^ 2) 2 4 = q11EdgeS003G034082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16399674459 : Int) * (16399674459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (268949322361176942681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03AtanDown ^ 2) = (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) := pow_two q11EdgeS003G034082P03AtanDown
  have hBridge8 : (q11EdgeS003G034082P03AtanDown ^ 2) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P03AtanDown ^ 2)) = N3.frac (-268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P03AtanH2 = N3.frac (303483947374718805526160626986332943322162062220612403701264630515408659) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_730625045e0db846
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P03AtanH3 = N3.frac (1004087444138447525432986531481240000203386849431) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cac24a2151b2800b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-268949322361176942681 : Int) * (1004087444138447525432986531481240000203386849431 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-38578376813200224193726190771235317137346510976920945177287066352073 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH3) = N3.frac (-38578376813200224193726190771235317137346510976920945177287066352073) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-38578376813200224193726190771235317137346510976920945177287066352073 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303483947374718805526160626986332943322162062220612403701264630515408659 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH3)) = N3.frac (303483947374718805526160626986332943322162062220612403701264630515408659) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303483947374718805526160626986332943322162062220612403701264630515408659 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303483947374718805526160626986332943322162062220612403701264630515408659 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH3)) = q11EdgeS003G034082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P03AtanDown ^ 2) 2 3 q11EdgeS003G034082P03AtanH3 q11EdgeS003G034082P03AtanH2 q11EdgeS003G034082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34ed9be2a95368af : q11EdgeS003G034082P03AtanH1 = N3.frac (458658599342651248393698025119835459968099394596715100335518043546670932339402926384838958640943) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P03AtanH1_exact : hsum (-q11EdgeS003G034082P03AtanDown ^ 2) 1 5 = q11EdgeS003G034082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16399674459 : Int) * (16399674459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (268949322361176942681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03AtanDown ^ 2) = (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) := pow_two q11EdgeS003G034082P03AtanDown
  have hBridge8 : (q11EdgeS003G034082P03AtanDown ^ 2) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P03AtanDown ^ 2)) = N3.frac (-268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P03AtanH1 = N3.frac (458658599342651248393698025119835459968099394596715100335518043546670932339402926384838958640943) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34ed9be2a95368af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P03AtanH2 = N3.frac (303483947374718805526160626986332943322162062220612403701264630515408659) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_730625045e0db846
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-268949322361176942681 : Int) * (303483947374718805526160626986332943322162062220612403701264630515408659 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-81621801993925706952473188343084051191801709449006069263892294628028957093855594718934074779 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH2) = N3.frac (-81621801993925706952473188343084051191801709449006069263892294628028957093855594718934074779) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-81621801993925706952473188343084051191801709449006069263892294628028957093855594718934074779 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (458658599342651248393698025119835459968099394596715100335518043546670932339402926384838958640943 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH2)) = N3.frac (458658599342651248393698025119835459968099394596715100335518043546670932339402926384838958640943) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (458658599342651248393698025119835459968099394596715100335518043546670932339402926384838958640943 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (458658599342651248393698025119835459968099394596715100335518043546670932339402926384838958640943 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH2)) = q11EdgeS003G034082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P03AtanDown ^ 2) 1 4 q11EdgeS003G034082P03AtanH2 q11EdgeS003G034082P03AtanH1 q11EdgeS003G034082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d54a040745a07337 : q11EdgeS003G034082P03AtanH0 = N3.frac (138653943171479122624027932096789393100330579504076223439580270075866469906706085512106905314199460287504956659356396259) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P03AtanH0_exact : hsum (-q11EdgeS003G034082P03AtanDown ^ 2) 0 6 = q11EdgeS003G034082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16399674459 : Int) * (16399674459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (268949322361176942681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P03AtanDown ^ 2) = (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) := pow_two q11EdgeS003G034082P03AtanDown
  have hBridge8 : (q11EdgeS003G034082P03AtanDown ^ 2) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P03AtanDown ^ 2)) = N3.frac (-268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P03AtanH0 = N3.frac (138653943171479122624027932096789393100330579504076223439580270075866469906706085512106905314199460287504956659356396259) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d54a040745a07337
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P03AtanH1 = N3.frac (458658599342651248393698025119835459968099394596715100335518043546670932339402926384838958640943) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34ed9be2a95368af
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-268949322361176942681 : Int) * (458658599342651248393698025119835459968099394596715100335518043546670932339402926384838958640943 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-41118639829444203194289055716127493550102727962148831597722707078470728964095840071311902995442768134373866523596061 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH1) = N3.frac (-41118639829444203194289055716127493550102727962148831597722707078470728964095840071311902995442768134373866523596061) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-41118639829444203194289055716127493550102727962148831597722707078470728964095840071311902995442768134373866523596061 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138653943171479122624027932096789393100330579504076223439580270075866469906706085512106905314199460287504956659356396259 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH1)) = N3.frac (138653943171479122624027932096789393100330579504076223439580270075866469906706085512106905314199460287504956659356396259) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138653943171479122624027932096789393100330579504076223439580270075866469906706085512106905314199460287504956659356396259 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138653943171479122624027932096789393100330579504076223439580270075866469906706085512106905314199460287504956659356396259 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P03AtanDown ^ 2)) * q11EdgeS003G034082P03AtanH1)) = q11EdgeS003G034082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P03AtanDown ^ 2) 0 5 q11EdgeS003G034082P03AtanH1 q11EdgeS003G034082P03AtanH0 q11EdgeS003G034082P03AtanH1_exact hBridge33
theorem q11EdgeS003G034082P03AtanP0_exact : (q11EdgeS003G034082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G034082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_256bedf1eeedd720 : q11EdgeS003G034082P03AtanP1 = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P03AtanP1_exact : (q11EdgeS003G034082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G034082P03AtanP1 = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_256bedf1eeedd720
  have hBridge2 : q11EdgeS003G034082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16399674459 : Int) * (16399674459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (268949322361176942681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P03AtanDown ^ 2) = (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) := pow_two q11EdgeS003G034082P03AtanDown
  have hBridge10 : (q11EdgeS003G034082P03AtanDown ^ 2) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (268949322361176942681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (268949322361176942681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P03AtanP0 * (q11EdgeS003G034082P03AtanDown ^ 2)) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (268949322361176942681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (268949322361176942681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P03AtanP0 * (q11EdgeS003G034082P03AtanDown ^ 2)) = q11EdgeS003G034082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P03AtanDown ^ 2) 0 q11EdgeS003G034082P03AtanP0 q11EdgeS003G034082P03AtanP1 q11EdgeS003G034082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c63b781c64884187 : q11EdgeS003G034082P03AtanP2 = N3.frac (72333737998536271842624408488394359467761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P03AtanP2_exact : (q11EdgeS003G034082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G034082P03AtanP2 = N3.frac (72333737998536271842624408488394359467761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c63b781c64884187
  have hBridge2 : q11EdgeS003G034082P03AtanP1 = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_256bedf1eeedd720
  have hBridge3 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16399674459 : Int) * (16399674459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (268949322361176942681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P03AtanDown ^ 2) = (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) := pow_two q11EdgeS003G034082P03AtanDown
  have hBridge10 : (q11EdgeS003G034082P03AtanDown ^ 2) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (268949322361176942681 : Int) * (268949322361176942681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (72333737998536271842624408488394359467761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P03AtanP1 * (q11EdgeS003G034082P03AtanDown ^ 2)) = N3.frac (72333737998536271842624408488394359467761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72333737998536271842624408488394359467761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (72333737998536271842624408488394359467761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P03AtanP1 * (q11EdgeS003G034082P03AtanDown ^ 2)) = q11EdgeS003G034082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P03AtanDown ^ 2) 1 q11EdgeS003G034082P03AtanP1 q11EdgeS003G034082P03AtanP2 q11EdgeS003G034082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e4680d705df68044 : q11EdgeS003G034082P03AtanP3 = N3.frac (19454109818557245647481332080807698084702941231253224364407241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P03AtanP3_exact : (q11EdgeS003G034082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G034082P03AtanP3 = N3.frac (19454109818557245647481332080807698084702941231253224364407241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e4680d705df68044
  have hBridge2 : q11EdgeS003G034082P03AtanP2 = N3.frac (72333737998536271842624408488394359467761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c63b781c64884187
  have hBridge3 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16399674459 : Int) * (16399674459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (268949322361176942681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P03AtanDown ^ 2) = (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) := pow_two q11EdgeS003G034082P03AtanDown
  have hBridge10 : (q11EdgeS003G034082P03AtanDown ^ 2) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72333737998536271842624408488394359467761 : Int) * (268949322361176942681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (19454109818557245647481332080807698084702941231253224364407241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P03AtanP2 * (q11EdgeS003G034082P03AtanDown ^ 2)) = N3.frac (19454109818557245647481332080807698084702941231253224364407241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19454109818557245647481332080807698084702941231253224364407241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (19454109818557245647481332080807698084702941231253224364407241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P03AtanP2 * (q11EdgeS003G034082P03AtanDown ^ 2)) = q11EdgeS003G034082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P03AtanDown ^ 2) 2 q11EdgeS003G034082P03AtanP2 q11EdgeS003G034082P03AtanP3 q11EdgeS003G034082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d98ebb997bca2359 : q11EdgeS003G034082P03AtanP4 = N3.frac (5232169652840890141924484892127681421228963046873707591113665780900548739198353121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P03AtanP4_exact : (q11EdgeS003G034082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G034082P03AtanP4 = N3.frac (5232169652840890141924484892127681421228963046873707591113665780900548739198353121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d98ebb997bca2359
  have hBridge2 : q11EdgeS003G034082P03AtanP3 = N3.frac (19454109818557245647481332080807698084702941231253224364407241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e4680d705df68044
  have hBridge3 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16399674459 : Int) * (16399674459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (268949322361176942681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P03AtanDown ^ 2) = (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) := pow_two q11EdgeS003G034082P03AtanDown
  have hBridge10 : (q11EdgeS003G034082P03AtanDown ^ 2) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19454109818557245647481332080807698084702941231253224364407241 : Int) * (268949322361176942681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5232169652840890141924484892127681421228963046873707591113665780900548739198353121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P03AtanP3 * (q11EdgeS003G034082P03AtanDown ^ 2)) = N3.frac (5232169652840890141924484892127681421228963046873707591113665780900548739198353121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5232169652840890141924484892127681421228963046873707591113665780900548739198353121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5232169652840890141924484892127681421228963046873707591113665780900548739198353121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P03AtanP3 * (q11EdgeS003G034082P03AtanDown ^ 2)) = q11EdgeS003G034082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P03AtanDown ^ 2) 3 q11EdgeS003G034082P03AtanP3 q11EdgeS003G034082P03AtanP4 q11EdgeS003G034082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8f35d8d19e5da6b0 : q11EdgeS003G034082P03AtanP5 = N3.frac (1407188482610271816348455834539860690585976079028379679214045839589418183539460491948424365073014457401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P03AtanP5_exact : (q11EdgeS003G034082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G034082P03AtanP5 = N3.frac (1407188482610271816348455834539860690585976079028379679214045839589418183539460491948424365073014457401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8f35d8d19e5da6b0
  have hBridge2 : q11EdgeS003G034082P03AtanP4 = N3.frac (5232169652840890141924484892127681421228963046873707591113665780900548739198353121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d98ebb997bca2359
  have hBridge3 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16399674459 : Int) * (16399674459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (268949322361176942681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P03AtanDown ^ 2) = (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) := pow_two q11EdgeS003G034082P03AtanDown
  have hBridge10 : (q11EdgeS003G034082P03AtanDown ^ 2) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5232169652840890141924484892127681421228963046873707591113665780900548739198353121 : Int) * (268949322361176942681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1407188482610271816348455834539860690585976079028379679214045839589418183539460491948424365073014457401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P03AtanP4 * (q11EdgeS003G034082P03AtanDown ^ 2)) = N3.frac (1407188482610271816348455834539860690585976079028379679214045839589418183539460491948424365073014457401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1407188482610271816348455834539860690585976079028379679214045839589418183539460491948424365073014457401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1407188482610271816348455834539860690585976079028379679214045839589418183539460491948424365073014457401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P03AtanP4 * (q11EdgeS003G034082P03AtanDown ^ 2)) = q11EdgeS003G034082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P03AtanDown ^ 2) 4 q11EdgeS003G034082P03AtanP4 q11EdgeS003G034082P03AtanP5 q11EdgeS003G034082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5ba0a69290d7f7c3 : q11EdgeS003G034082P03AtanP6 = N3.frac (378462388832485429167719221521555706382013333816397292080865335006291380172903271405686051756787847726436793182605293232081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P03AtanP6_exact : (q11EdgeS003G034082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G034082P03AtanP6 = N3.frac (378462388832485429167719221521555706382013333816397292080865335006291380172903271405686051756787847726436793182605293232081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5ba0a69290d7f7c3
  have hBridge2 : q11EdgeS003G034082P03AtanP5 = N3.frac (1407188482610271816348455834539860690585976079028379679214045839589418183539460491948424365073014457401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8f35d8d19e5da6b0
  have hBridge3 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16399674459 : Int) * (16399674459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (268949322361176942681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P03AtanDown ^ 2) = (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanDown) := pow_two q11EdgeS003G034082P03AtanDown
  have hBridge10 : (q11EdgeS003G034082P03AtanDown ^ 2) = N3.frac (268949322361176942681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1407188482610271816348455834539860690585976079028379679214045839589418183539460491948424365073014457401 : Int) * (268949322361176942681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (378462388832485429167719221521555706382013333816397292080865335006291380172903271405686051756787847726436793182605293232081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P03AtanP5 * (q11EdgeS003G034082P03AtanDown ^ 2)) = N3.frac (378462388832485429167719221521555706382013333816397292080865335006291380172903271405686051756787847726436793182605293232081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (378462388832485429167719221521555706382013333816397292080865335006291380172903271405686051756787847726436793182605293232081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (378462388832485429167719221521555706382013333816397292080865335006291380172903271405686051756787847726436793182605293232081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P03AtanP5 * (q11EdgeS003G034082P03AtanDown ^ 2)) = q11EdgeS003G034082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P03AtanDown ^ 2) 5 q11EdgeS003G034082P03AtanP5 q11EdgeS003G034082P03AtanP6 q11EdgeS003G034082P03AtanP5_exact hBridge19
def q11EdgeS003G034082P03AtanSeries : QI := ⟨((8934092944000561429498530394095476294215401326199581940281932936689968985345041846063669846387765162029049896984057207874070994815355113719486997598159587 : Rat) / (715 * 2 ^ 507)), ((8934092944273028497255962019980694062280506242825977540254905064124488551128761760673770911932203516585062735390990798524014779957103369565431205808192797 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS003G034082P03AtanShifted : QI := ⟨((7851121367923850617008959849225839437543140257733081012135489796397803377362409064247671553983568270561439189284197795000489027657509046915368601008643174025102929039219 : Rat) / (68187713623046875 * 2 ^ 507)), ((7851121367949835101524778735291754314094989542738051500568822839261863030153503039946754633859356957798401183084005065772931090398260013106037788063104850846285299576973 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS003G034082P03AtanPositive : QI := ⟨((37026910971887127265889362486235632948990624013522656890675795074212795084198674951373863909395943124912328653996408451111968648138237257570549071704486729292845636783987 : Rat) / (68187713623046875 * 2 ^ 507)), ((37026910971913111750548032585964007630050495187762962669260183968085203816853083949545404000040124286925995855072401114484684391247103790824913958126032638049643845775501 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS003G034082P03AtanValue : QI := ⟨((712481156275 : Rat) / 549755813888), ((178120289069 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_576801dfff73dcf0 : q11EdgeS003G034082P03AtanSeries.lo = N3.frac (8934092944000561429498530394095476294215401326199581940281932936689968985345041846063669846387765162029049896984057207874070994815355113719486997598159587) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a27196d4e9be8f42 : q11EdgeS003G034082P03AtanSeries.hi = N3.frac (8934092944273028497255962019980694062280506242825977540254905064124488551128761760673770911932203516585062735390990798524014779957103369565431205808192797) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P03AtanSeries_exact : atser q11EdgeS003G034082P03AtanRatio = q11EdgeS003G034082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082P03AtanRatio q11EdgeS003G034082P03AtanDown q11EdgeS003G034082P03AtanUp q11EdgeS003G034082P03AtanH0 q11EdgeS003G034082P03AtanP6 q11EdgeS003G034082P03AtanSeries
    q11EdgeS003G034082P03AtanDown_exact q11EdgeS003G034082P03AtanUp_exact q11EdgeS003G034082P03AtanH0_exact q11EdgeS003G034082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P03AtanDown = N3.frac (16399674459) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G034082P03AtanUp = N3.frac (32799348919) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082P03AtanH0 = N3.frac (138653943171479122624027932096789393100330579504076223439580270075866469906706085512106905314199460287504956659356396259) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d54a040745a07337
  have hBridge7 : q11EdgeS003G034082P03AtanP6 = N3.frac (378462388832485429167719221521555706382013333816397292080865335006291380172903271405686051756787847726436793182605293232081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5ba0a69290d7f7c3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (16399674459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16399674459 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G034082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (16399674459 : Int) * (138653943171479122624027932096789393100330579504076223439580270075866469906706085512106905314199460287504956659356396259 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (2273879530468943624548999937710303325929602229149667727931261684843509338823499903392769550358808258908579834562349055107005448881 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanH0) = N3.frac (2273879530468943624548999937710303325929602229149667727931261684843509338823499903392769550358808258908579834562349055107005448881) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16399674459 : Int) * (378462388832485429167719221521555706382013333816397292080865335006291380172903271405686051756787847726436793182605293232081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6206659971828238122211498544470420235898807367586211666335330197121155351733420783949374570368345746240826696234637350496364335119179 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanP6) = N3.frac (6206659971828238122211498544470420235898807367586211666335330197121155351733420783949374570368345746240826696234637350496364335119179) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6206659971828238122211498544470420235898807367586211666335330197121155351733420783949374570368345746240826696234637350496364335119179 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6206659971828238122211498544470420235898807367586211666335330197121155351733420783949374570368345746240826696234637350496364335119179 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanP6) / (13 : Rat)) = N3.frac (6206659971828238122211498544470420235898807367586211666335330197121155351733420783949374570368345746240826696234637350496364335119179) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((2273879530468943624548999937710303325929602229149667727931261684843509338823499903392769550358808258908579834562349055107005448881 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6206659971828238122211498544470420235898807367586211666335330197121155351733420783949374570368345746240826696234637350496364335119179 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (8934092944000561429498530394095476294215401326199581940281932936689968985345041846063669846387765162029049896984057207874070994815355113719486997598159587 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanH0) - ((q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanP6) / (13 : Rat))) = N3.frac (8934092944000561429498530394095476294215401326199581940281932936689968985345041846063669846387765162029049896984057207874070994815355113719486997598159587) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((2273879530468943624548999937710303325929602229149667727931261684843509338823499903392769550358808258908579834562349055107005448881 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6206659971828238122211498544470420235898807367586211666335330197121155351733420783949374570368345746240826696234637350496364335119179 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (8934092944000561430181262990996582487658666166091328166230801747124452268641928167746996935078441448263481099724575239960561931401165222274087074461269277 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanH0) + ((q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanP6) / (13 : Rat))) = N3.frac (8934092944000561430181262990996582487658666166091328166230801747124452268641928167746996935078441448263481099724575239960561931401165222274087074461269277) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32799348919 : Int) * 549755813888 - (16399674459 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G034082P03AtanUp - q11EdgeS003G034082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((8934092944000561430181262990996582487658666166091328166230801747124452268641928167746996935078441448263481099724575239960561931401165222274087074461269277 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (8934092944273028497255962019980694062280506242825977540254905064124488551128761760673770911932203516585062735390990798524014779957103369565431205808192797 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanH0) + ((q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P03AtanUp - q11EdgeS003G034082P03AtanDown)) = N3.frac (8934092944273028497255962019980694062280506242825977540254905064124488551128761760673770911932203516585062735390990798524014779957103369565431205808192797) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G034082P03AtanSeries.lo = N3.frac (8934092944000561429498530394095476294215401326199581940281932936689968985345041846063669846387765162029049896984057207874070994815355113719486997598159587) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_576801dfff73dcf0
  have hBridge52 : q11EdgeS003G034082P03AtanSeries.hi = N3.frac (8934092944273028497255962019980694062280506242825977540254905064124488551128761760673770911932203516585062735390990798524014779957103369565431205808192797) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a27196d4e9be8f42
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (8934092944000561429498530394095476294215401326199581940281932936689968985345041846063669846387765162029049896984057207874070994815355113719486997598159587 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (8934092944000561429498530394095476294215401326199581940281932936689968985345041846063669846387765162029049896984057207874070994815355113719486997598159587 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanH0) - ((q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanP6) / (13 : Rat))) = q11EdgeS003G034082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (8934092944273028497255962019980694062280506242825977540254905064124488551128761760673770911932203516585062735390990798524014779957103369565431205808192797 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (8934092944273028497255962019980694062280506242825977540254905064124488551128761760673770911932203516585062735390990798524014779957103369565431205808192797 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanH0) + ((q11EdgeS003G034082P03AtanDown * q11EdgeS003G034082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P03AtanUp - q11EdgeS003G034082P03AtanDown)) = q11EdgeS003G034082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0226052372dd91de : q11EdgeS003G034082P03AtanShifted.lo = N3.frac (7851121367923850617008959849225839437543140257733081012135489796397803377362409064247671553983568270561439189284197795000489027657509046915368601008643174025102929039219) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84e8d7e6ff9cd133 : q11EdgeS003G034082P03AtanShifted.hi = N3.frac (7851121367949835101524778735291754314094989542738051500568822839261863030153503039946754633859356957798401183084005065772931090398260013106037788063104850846285299576973) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P03AtanShifted_exact : atanS q11EdgeS003G034082P03AtanReduced = q11EdgeS003G034082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082P03AtanReduced q11EdgeS003G034082P03AtanRatio q11EdgeS003G034082P03AtanIndex q11EdgeS003G034082P03AtanSeries q11EdgeS003G034082P03AtanShifted
    q11EdgeS003G034082P03AtanIndex_exact q11EdgeS003G034082P03AtanRatio_exact q11EdgeS003G034082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G034082P03AtanSeries.lo = N3.frac (8934092944000561429498530394095476294215401326199581940281932936689968985345041846063669846387765162029049896984057207874070994815355113719486997598159587) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_576801dfff73dcf0
  have hBridge9 : q11EdgeS003G034082P03AtanSeries.hi = N3.frac (8934092944273028497255962019980694062280506242825977540254905064124488551128761760673770911932203516585062735390990798524014779957103369565431205808192797) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a27196d4e9be8f42
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (8934092944000561429498530394095476294215401326199581940281932936689968985345041846063669846387765162029049896984057207874070994815355113719486997598159587 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (7851121367923850617008959849225839437543140257733081012135489796397803377362409064247671553983568270561439189284197795000489027657509046915368601008643174025102929039219 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G034082P03AtanSeries.lo) = N3.frac (7851121367923850617008959849225839437543140257733081012135489796397803377362409064247671553983568270561439189284197795000489027657509046915368601008643174025102929039219) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (8934092944273028497255962019980694062280506242825977540254905064124488551128761760673770911932203516585062735390990798524014779957103369565431205808192797 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (7851121367949835101524778735291754314094989542738051500568822839261863030153503039946754633859356957798401183084005065772931090398260013106037788063104850846285299576973 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G034082P03AtanSeries.hi) = N3.frac (7851121367949835101524778735291754314094989542738051500568822839261863030153503039946754633859356957798401183084005065772931090398260013106037788063104850846285299576973) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G034082P03AtanShifted.lo = N3.frac (7851121367923850617008959849225839437543140257733081012135489796397803377362409064247671553983568270561439189284197795000489027657509046915368601008643174025102929039219) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0226052372dd91de
  have hBridge21 : q11EdgeS003G034082P03AtanShifted.hi = N3.frac (7851121367949835101524778735291754314094989542738051500568822839261863030153503039946754633859356957798401183084005065772931090398260013106037788063104850846285299576973) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84e8d7e6ff9cd133
  have hInt22 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (7851121367923850617008959849225839437543140257733081012135489796397803377362409064247671553983568270561439189284197795000489027657509046915368601008643174025102929039219 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (7851121367923850617008959849225839437543140257733081012135489796397803377362409064247671553983568270561439189284197795000489027657509046915368601008643174025102929039219 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G034082P03AtanSeries.lo) = q11EdgeS003G034082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (7851121367949835101524778735291754314094989542738051500568822839261863030153503039946754633859356957798401183084005065772931090398260013106037788063104850846285299576973 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (7851121367949835101524778735291754314094989542738051500568822839261863030153503039946754633859356957798401183084005065772931090398260013106037788063104850846285299576973 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G034082P03AtanSeries.hi) = q11EdgeS003G034082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G034082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_88b26e2207ab5c35 : q11EdgeS003G034082P03AtanPositive.lo = N3.frac (37026910971887127265889362486235632948990624013522656890675795074212795084198674951373863909395943124912328653996408451111968648138237257570549071704486729292845636783987) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1c2c0214f6c6a61 : q11EdgeS003G034082P03AtanPositive.hi = N3.frac (37026910971913111750548032585964007630050495187762962669260183968085203816853083949545404000040124286925995855072401114484684391247103790824913958126032638049643845775501) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P03AtanPositive_exact : atanP q11EdgeS003G034082P03AtanMagnitude = q11EdgeS003G034082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082P03AtanMagnitude q11EdgeS003G034082P03AtanReduced q11EdgeS003G034082P03AtanShifted q11EdgeS003G034082P03AtanPositive
    q11EdgeS003G034082P03AtanReduced_exact q11EdgeS003G034082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P03AtanMagnitude = N3.frac (545498952452453005551) (153794380506250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (153794380506250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153794380506249999999 rfl
  have hInt7 : (1 : Int) * 153794380506250000000 < (545498952452453005551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391704571946203005550 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082P03AtanShifted.lo = N3.frac (7851121367923850617008959849225839437543140257733081012135489796397803377362409064247671553983568270561439189284197795000489027657509046915368601008643174025102929039219) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0226052372dd91de
  have hBridge24 : q11EdgeS003G034082P03AtanShifted.hi = N3.frac (7851121367949835101524778735291754314094989542738051500568822839261863030153503039946754633859356957798401183084005065772931090398260013106037788063104850846285299576973) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84e8d7e6ff9cd133
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) - (7851121367949835101524778735291754314094989542738051500568822839261863030153503039946754633859356957798401183084005065772931090398260013106037788063104850846285299576973 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (37026910971887127265889362486235632948990624013522656890675795074212795084198674951373863909395943124912328653996408451111968648138237257570549071704486729292845636783987 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P03AtanShifted.hi) = N3.frac (37026910971887127265889362486235632948990624013522656890675795074212795084198674951373863909395943124912328653996408451111968648138237257570549071704486729292845636783987) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) - (7851121367923850617008959849225839437543140257733081012135489796397803377362409064247671553983568270561439189284197795000489027657509046915368601008643174025102929039219 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (37026910971913111750548032585964007630050495187762962669260183968085203816853083949545404000040124286925995855072401114484684391247103790824913958126032638049643845775501 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P03AtanShifted.lo) = N3.frac (37026910971913111750548032585964007630050495187762962669260183968085203816853083949545404000040124286925995855072401114484684391247103790824913958126032638049643845775501) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082P03AtanPositive.lo = N3.frac (37026910971887127265889362486235632948990624013522656890675795074212795084198674951373863909395943124912328653996408451111968648138237257570549071704486729292845636783987) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88b26e2207ab5c35
  have hBridge46 : q11EdgeS003G034082P03AtanPositive.hi = N3.frac (37026910971913111750548032585964007630050495187762962669260183968085203816853083949545404000040124286925995855072401114484684391247103790824913958126032638049643845775501) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1c2c0214f6c6a61
  have hInt47 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (37026910971887127265889362486235632948990624013522656890675795074212795084198674951373863909395943124912328653996408451111968648138237257570549071704486729292845636783987 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (37026910971887127265889362486235632948990624013522656890675795074212795084198674951373863909395943124912328653996408451111968648138237257570549071704486729292845636783987 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P03AtanShifted.hi) = q11EdgeS003G034082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (37026910971913111750548032585964007630050495187762962669260183968085203816853083949545404000040124286925995855072401114484684391247103790824913958126032638049643845775501 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (37026910971913111750548032585964007630050495187762962669260183968085203816853083949545404000040124286925995855072401114484684391247103790824913958126032638049643845775501 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P03AtanShifted.lo) = q11EdgeS003G034082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082P03AtanValue_exact : atanI q11EdgeS003G034082P03AtanArgument = q11EdgeS003G034082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082P03AtanArgument q11EdgeS003G034082P03AtanMagnitude q11EdgeS003G034082P03AtanPositive q11EdgeS003G034082P03AtanValue
    q11EdgeS003G034082P03AtanMagnitude_exact q11EdgeS003G034082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P03AtanArgument = N3.frac (545498952452453005551) (153794380506250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (153794380506250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153794380506249999999 rfl
  have hInt7 : (0 : Int) * 153794380506250000000 ≤ (545498952452453005551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545498952452453005551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P03AtanPositive.lo = N3.frac (37026910971887127265889362486235632948990624013522656890675795074212795084198674951373863909395943124912328653996408451111968648138237257570549071704486729292845636783987) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88b26e2207ab5c35
  have hBridge10 : q11EdgeS003G034082P03AtanPositive.hi = N3.frac (37026910971913111750548032585964007630050495187762962669260183968085203816853083949545404000040124286925995855072401114484684391247103790824913958126032638049643845775501) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1c2c0214f6c6a61
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1424962312550 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) ≤ (37026910971887127265889362486235632948990624013522656890675795074212795084198674951373863909395943124912328653996408451111968648138237257570549071704486729292845636783987 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10073844024128045403185932783583329857219873784483852429200895836257411601115348582587689719942307596379397992196181628367741015543014692472778029766967491460808061222912 rfl
  have hInt13 : (37026910971887127265889362486235632948990624013522656890675795074212795084198674951373863909395943124912328653996408451111968648138237257570549071704486729292845636783987 : Int) * 1099511627776 < ((1424962312550 : Int)+1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18496398708363915498418445063483728172991296417185963543462108658233990552563146372753351735294770923675338081426931784371398857873831694650389660985032508539191938777087 rfl
  have hBridge14 : (rdn q11EdgeS003G034082P03AtanPositive.lo) = N3.frac (1424962312550) 1099511627776 := root129_rdn_cert (1424962312550 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1424962312552 : Int)-1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) < (37026910971913111750548032585964007630050495187762962669260183968085203816853083949545404000040124286925995855072401114484684391247103790824913958126032638049643845775501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10073844315610945605307055963480063528827830382114510140406129036612452290288306368272866132987631290531253898541369106999897898962939231760912194515338765681805571915775 rfl
  have hInt17 : (37026910971913111750548032585964007630050495187762962669260183968085203816853083949545404000040124286925995855072401114484684391247103790824913958126032638049643845775501 : Int) * 1099511627776 ≤ (1424962312552 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18496398416881015296297321883586994501383339819555305832256875457878949863390188587068175322249447229523482175081744305739241974453907155362255496236661234318194428084224 rfl
  have hBridge18 : (rup q11EdgeS003G034082P03AtanPositive.hi) = N3.frac (1424962312552) 1099511627776 := root129_rup_cert (1424962312552 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082P03AtanValue.lo = N3.frac (712481156275) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G034082P03AtanValue.hi = N3.frac (178120289069) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1424962312550 : Int) * 549755813888 = (712481156275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082P03AtanPositive.lo) = q11EdgeS003G034082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1424962312552 : Int) * 137438953472 = (178120289069 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082P03AtanPositive.hi) = q11EdgeS003G034082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082P03 : EV := ⟨⟨((-38722098753 : Rat) / 274877906944), ((-38722098743 : Rat) / 274877906944)⟩, ⟨((1209876201431 : Rat) / 2199023255552), ((302469050369 : Rat) / 549755813888)⟩, ⟨((712481156275 : Rat) / 549755813888), ((178120289069 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G034082P03AtU_exact : edge q11EdgeS003G034082P03U q11EdgeS003G034082Y = q11EdgeS003G034082P03 := by
  refine q11Edge082_exact q11EdgeS003G034082P03U q11EdgeS003G034082Y q11EdgeS003G034082P03LogArgument q11EdgeS003G034082P03AtanArgument q11EdgeS003G034082P03LogValue q11EdgeS003G034082P03AtanValue q11EdgeS003G034082P03
    q11EdgeS003G034082P03LogArgument_exact q11EdgeS003G034082P03AtanArgument_exact q11EdgeS003G034082P03LogValue_exact q11EdgeS003G034082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P03U = N3.frac (545498952452453005551) (326933110871448651250) := rfl
  have hBridge5 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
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
  have hInt17 : 0 < (326933110871448651250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326933110871448651249 rfl
  have hInt18 : (0 : Int) * 326933110871448651250 ≤ (545498952452453005551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545498952452453005551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082P03LogValue.lo = N3.frac (1209876201431) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G034082P03LogValue.hi = N3.frac (302469050369) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1209876201431 : Int) * (2199023255552 : Int) = (1209876201431 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P03LogValue.lo) = N3.frac (1209876201431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (302469050369 : Int) * (549755813888 : Int) = (302469050369 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P03LogValue.hi) = N3.frac (302469050369) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082P03AtanValue.lo = N3.frac (712481156275) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G034082P03AtanValue.hi = N3.frac (178120289069) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1209876201431 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-989147054121 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P03LogValue.lo) - (1 : Rat)) = N3.frac (-989147054121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (326933110871448651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (718933513816275976838174474240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (545498952452453005551 : Int) * (-989147054121 : Int) * (718933513816275976838174474240000 : Int) = (-539578681844435338760964110425671 : Int) * 326933110871448651250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P03LogValue.lo) - (1 : Rat))) = N3.frac (-539578681844435338760964110425671) (718933513816275976838174474240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (712481156275 : Int) * (2246667230675862427619295232 : Int) = (1369694975646128998302734375 : Int) * 261546488697158921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082P03AtanValue.lo) = N3.frac (1369694975646128998302734375) (2246667230675862427619295232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (718933513816275976838174474240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (718933513816275976838174474240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-539578681844435338760964110425671 : Int) * 2246667230675862427619295232 + (1369694975646128998302734375 : Int) * 718933513816275976838174474240000) * (718933513816275976838174474240000 : Int) = (-101276289637674059304089110425671 : Int) * 718933513816275976838174474240000 * 2246667230675862427619295232 := rfl
  have hBridge57 : ((q11EdgeS003G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P03AtanValue.lo)) = N3.frac (-101276289637674059304089110425671) (718933513816275976838174474240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((302469050369 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-247286763519 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P03LogValue.hi) - (1 : Rat)) = N3.frac (-247286763519) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (326933110871448651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10572551673768764365267271680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (545498952452453005551 : Int) * (-247286763519 : Int) * (10572551673768764365267271680000 : Int) = (-7934980614998351263244172429057 : Int) * 326933110871448651250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P03LogValue.hi) - (1 : Rat))) = N3.frac (-7934980614998351263244172429057) (10572551673768764365267271680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (561666807668965606904823808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (178120289069 : Int) * (561666807668965606904823808 : Int) = (342423743912012857014765625 : Int) * 261546488697158921 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082P03AtanValue.hi) = N3.frac (342423743912012857014765625) (561666807668965606904823808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10572551673768764365267271680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (561666807668965606904823808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (179733378454068994209543618560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7934980614998351263244172429057 : Int) * 561666807668965606904823808 + (342423743912012857014765625 : Int) * 10572551673768764365267271680000) * (179733378454068994209543618560000 : Int) = (-25319072403127857230425931293969 : Int) * 10572551673768764365267271680000 * 561666807668965606904823808 := rfl
  have hBridge77 : ((q11EdgeS003G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P03AtanValue.hi)) = N3.frac (-25319072403127857230425931293969) (179733378454068994209543618560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (718933513816275976838174474240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-154888395012 : Int) * 718933513816275976838174474240000 ≤ (-101276289637674059304089110425671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 707866895348755189975205023842304 rfl
  have hInt80 : (-101276289637674059304089110425671 : Int) * 1099511627776 < ((-154888395012 : Int)+1) * 718933513816275976838174474240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11066618467520786862969450397695 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P03AtanValue.lo))) = N3.frac (-154888395012) 1099511627776 := root129_rdn_cert (-154888395012 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (179733378454068994209543618560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-154888394972 : Int)-1) * 179733378454068994209543618560000 < (-25319072403127857230425931293969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84016136844095086760340337197055 rfl
  have hInt84 : (-25319072403127857230425931293969 : Int) * 1099511627776 ≤ (-154888394972 : Int) * 179733378454068994209543618560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95717241609973907449203281362944 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P03AtanValue.hi))) = N3.frac (-154888394972) 1099511627776 := root129_rup_cert (-154888394972 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082P03.g.lo = N3.frac (-38722098753) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-154888395012 : Int) * 274877906944 = (-38722098753 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P03AtanValue.lo))) = q11EdgeS003G034082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082P03.g.hi = N3.frac (-38722098743) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-154888394972 : Int) * 274877906944 = (-38722098743 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P03AtanValue.hi))) = q11EdgeS003G034082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082P03.l.lo = N3.frac (1209876201431) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1209876201431 : Int) * 2199023255552 = (1209876201431 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P03LogValue.lo) = q11EdgeS003G034082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082P03.l.hi = N3.frac (302469050369) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (302469050369 : Int) * 549755813888 = (302469050369 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P03LogValue.hi) = q11EdgeS003G034082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082P03.a.lo = N3.frac (712481156275) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (712481156275 : Int) * 549755813888 = (712481156275 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G034082P03AtanValue.lo = q11EdgeS003G034082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082P03.a.hi = N3.frac (178120289069) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (178120289069 : Int) * 137438953472 = (178120289069 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G034082P03AtanValue.hi = q11EdgeS003G034082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082P03_exact : edge (q11EdgeS003G034082X - pinnedEdge 3) q11EdgeS003G034082Y = q11EdgeS003G034082P03 := by
  rw [q11EdgeS003G034082P03U_exact]
  exact q11EdgeS003G034082P03AtU_exact

end Li2Lean.P0.Q11Data
end
