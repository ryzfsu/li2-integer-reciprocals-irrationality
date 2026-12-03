/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G035.Coordinates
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
def q11EdgeS003G035082P03U : Rat := ((2179278602649130073631 : Rat) / 1311237612681720751250)
def q11EdgeS003G035082P03LogArgument : Rat := ((5150675433794609702716471590216187481524161 : Rat) / 1719344076911258324304535212684864376562500)
def q11EdgeS003G035082P03AtanArgument : Rat := ((726426200883043357877 : Rat) / 211192436162500000000)
theorem q11EdgeS003G035082P03U_exact : q11EdgeS003G035082X - pinnedEdge 3 = q11EdgeS003G035082P03U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1311237612681720751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 32 - (20 : Int) * 5244950450726883005000) * (1311237612681720751250 : Int) = (2179278602649130073631 : Int) * 5244950450726883005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G035082X - pinnedEdge 3) = N3.frac (2179278602649130073631) (1311237612681720751250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082P03U = N3.frac (2179278602649130073631) (1311237612681720751250) := rfl
  have hInt9 : (1311237612681720751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1311237612681720751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2179278602649130073631 : Int) * 1311237612681720751250 = (2179278602649130073631 : Int) * 1311237612681720751250 := rfl
  have hBridge12 : (q11EdgeS003G035082X - pinnedEdge 3) = q11EdgeS003G035082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082P03LogArgument_exact : q11EdgeS003G035082P03U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082P03LogArgument := by
  have hBridge1 : q11EdgeS003G035082P03U = N3.frac (2179278602649130073631) (1311237612681720751250) := rfl
  have hInt2 : (1311237612681720751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1311237612681720751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1719344076911258324304535212684864376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179278602649130073631 : Int) * (2179278602649130073631 : Int) * (1719344076911258324304535212684864376562500 : Int) = (4749255227964344963178815340216187481524161 : Int) * 1311237612681720751250 * 1311237612681720751250 := rfl
  have hBridge6 : (q11EdgeS003G035082P03U * q11EdgeS003G035082P03U) = N3.frac (4749255227964344963178815340216187481524161) (1719344076911258324304535212684864376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03U ^ 2) = (q11EdgeS003G035082P03U * q11EdgeS003G035082P03U) := pow_two q11EdgeS003G035082P03U
  have hBridge8 : (q11EdgeS003G035082P03U ^ 2) = N3.frac (4749255227964344963178815340216187481524161) (1719344076911258324304535212684864376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt10 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (506861846790000000 : Int) * (506861846790000000 : Int) * (1100380209223205327554902536118313201 : Int) = (256908931731369433304100000000000000 : Int) * 1048990090145376601 * 1048990090145376601 := rfl
  have hBridge14 : (q11EdgeS003G035082Y * q11EdgeS003G035082Y) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G035082Y ^ 2) = (q11EdgeS003G035082Y * q11EdgeS003G035082Y) := pow_two q11EdgeS003G035082Y
  have hBridge16 : (q11EdgeS003G035082Y ^ 2) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := hBridge15.trans hBridge14
  have hInt17 : (1719344076911258324304535212684864376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1719344076911258324304535212684864376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4749255227964344963178815340216187481524161 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 1719344076911258324304535212684864376562500) * (1719344076911258324304535212684864376562500 : Int) = (5150675433794609702716471590216187481524161 : Int) * 1719344076911258324304535212684864376562500 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082P03U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (5150675433794609702716471590216187481524161) (1719344076911258324304535212684864376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082P03LogArgument = N3.frac (5150675433794609702716471590216187481524161) (1719344076911258324304535212684864376562500) := rfl
  have hInt23 : (1719344076911258324304535212684864376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1719344076911258324304535212684864376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5150675433794609702716471590216187481524161 : Int) * 1719344076911258324304535212684864376562500 = (5150675433794609702716471590216187481524161 : Int) * 1719344076911258324304535212684864376562500 := rfl
  have hBridge26 : ((q11EdgeS003G035082P03U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082P03AtanArgument_exact : q11EdgeS003G035082P03U / q11EdgeS003G035082Y = q11EdgeS003G035082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G035082P03U = N3.frac (2179278602649130073631) (1311237612681720751250) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (1311237612681720751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (211192436162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2179278602649130073631 : Int) * 1048990090145376601 * (211192436162500000000 : Int) = (726426200883043357877 : Int) * 1311237612681720751250 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082P03U / q11EdgeS003G035082Y) = N3.frac (726426200883043357877) (211192436162500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082P03AtanArgument = N3.frac (726426200883043357877) (211192436162500000000) := rfl
  have hInt10 : (211192436162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (211192436162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (726426200883043357877 : Int) * 211192436162500000000 = (726426200883043357877 : Int) * 211192436162500000000 := rfl
  have hBridge13 : (q11EdgeS003G035082P03U / q11EdgeS003G035082Y) = q11EdgeS003G035082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082P03LogK : Int := 2
def q11EdgeS003G035082P03LogDown : Rat := ((823457562451 : Rat) / 1099511627776)
def q11EdgeS003G035082P03LogUp : Rat := ((205864390613 : Rat) / 274877906944)
def q11EdgeS003G035082P03LogY : Rat := ((-276054065325 : Rat) / 1922969190227)
theorem q11EdgeS003G035082P03LogK_exact : logRed q11EdgeS003G035082P03LogArgument = q11EdgeS003G035082P03LogK := by
  have hBridge1 : q11EdgeS003G035082P03LogArgument = N3.frac (5150675433794609702716471590216187481524161) (1719344076911258324304535212684864376562500) := rfl
  have hInt2 : (1719344076911258324304535212684864376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-693178967421892612652094953342668825354559 : Int) * 5150675433794609702716471590216187481524161 + (2076570900885090693239253911739178957812832 : Int) * 1719344076911258324304535212684864376562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082P03LogArgument.num = (5150675433794609702716471590216187481524161 : Int) ∧ q11EdgeS003G035082P03LogArgument.den = (1719344076911258324304535212684864376562500 : Nat) := N3.canonical hInt2 (-693178967421892612652094953342668825354559) (2076570900885090693239253911739178957812832) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5150675433794609702716471590216187481524161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5150675433794609702716471590216187481524161 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5150675433794609702716471590216187481524161 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1719344076911258324304535212684864376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1719344076911258324304535212684864376562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1719344076911258324304535212684864376562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1719344076911258324304535212684864376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3438688153822516648609070425369728753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5150675433794609702716471590216187481524161 : Int) * 1 * (3438688153822516648609070425369728753125000 : Int) = (5150675433794609702716471590216187481524161 : Int) * 1719344076911258324304535212684864376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082P03LogArgument / pow2z (1 : Int)) = N3.frac (5150675433794609702716471590216187481524161) (3438688153822516648609070425369728753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3438688153822516648609070425369728753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3438688153822516648609070425369728753124999 rfl
  have hInt41 : (4 : Int) * 3438688153822516648609070425369728753125000 < (5150675433794609702716471590216187481524161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1697273686093762513713133069169647432072482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G035082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G035082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5150675433794609702716471590216187481524161 : Int) - (Nat.log2 1719344076911258324304535212684864376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G035082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G035082P03LogDown_exact : rdn (q11EdgeS003G035082P03LogArgument / pow2z q11EdgeS003G035082P03LogK) = q11EdgeS003G035082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G035082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P03LogArgument = N3.frac (5150675433794609702716471590216187481524161) (1719344076911258324304535212684864376562500) := rfl
  have hInt10 : (1719344076911258324304535212684864376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5150675433794609702716471590216187481524161 : Int) * 1 * (6877376307645033297218140850739457506250000 : Int) = (5150675433794609702716471590216187481524161 : Int) * 1719344076911258324304535212684864376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P03LogArgument / pow2z q11EdgeS003G035082P03LogK) = N3.frac (5150675433794609702716471590216187481524161) (6877376307645033297218140850739457506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6877376307645033297218140850739457506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823457562451 : Int) * 6877376307645033297218140850739457506250000 ≤ (5150675433794609702716471590216187481524161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5728439604409462997958434572704088763945936 rfl
  have hInt18 : (5150675433794609702716471590216187481524161 : Int) * 1099511627776 < ((823457562451 : Int)+1) * 6877376307645033297218140850739457506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148936703235570299259706278035368742304063 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082P03LogArgument / pow2z q11EdgeS003G035082P03LogK)) = N3.frac (823457562451) 1099511627776 := root129_rdn_cert (823457562451 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P03LogDown = N3.frac (823457562451) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823457562451 : Int) * 1099511627776 = (823457562451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082P03LogArgument / pow2z q11EdgeS003G035082P03LogK)) = q11EdgeS003G035082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P03LogUp_exact : rup (q11EdgeS003G035082P03LogArgument / pow2z q11EdgeS003G035082P03LogK) = q11EdgeS003G035082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G035082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P03LogArgument = N3.frac (5150675433794609702716471590216187481524161) (1719344076911258324304535212684864376562500) := rfl
  have hInt10 : (1719344076911258324304535212684864376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5150675433794609702716471590216187481524161 : Int) * 1 * (6877376307645033297218140850739457506250000 : Int) = (5150675433794609702716471590216187481524161 : Int) * 1719344076911258324304535212684864376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P03LogArgument / pow2z q11EdgeS003G035082P03LogK) = N3.frac (5150675433794609702716471590216187481524161) (6877376307645033297218140850739457506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6877376307645033297218140850739457506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823457562452 : Int)-1) * 6877376307645033297218140850739457506250000 < (5150675433794609702716471590216187481524161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5728439604409462997958434572704088763945935 rfl
  have hInt18 : (5150675433794609702716471590216187481524161 : Int) * 1099511627776 ≤ (823457562452 : Int) * 6877376307645033297218140850739457506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1148936703235570299259706278035368742304064 rfl
  have hBridge19 : (rup (q11EdgeS003G035082P03LogArgument / pow2z q11EdgeS003G035082P03LogK)) = N3.frac (823457562452) 1099511627776 := root129_rup_cert (823457562452 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P03LogUp = N3.frac (205864390613) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823457562452 : Int) * 274877906944 = (205864390613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082P03LogArgument / pow2z q11EdgeS003G035082P03LogK)) = q11EdgeS003G035082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P03LogY_exact : logCoordinate q11EdgeS003G035082P03LogDown = q11EdgeS003G035082P03LogY := by
  have hBridge1 : q11EdgeS003G035082P03LogDown = N3.frac (823457562451) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((823457562451 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-276054065325 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082P03LogDown - (1 : Rat)) = N3.frac (-276054065325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((823457562451 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1922969190227 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082P03LogDown + (1 : Rat)) = N3.frac (1922969190227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-276054065325 : Int) * 1099511627776 * (1922969190227 : Int) = (-276054065325 : Int) * 1099511627776 * (1922969190227 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082P03LogDown - (1 : Rat)) / (q11EdgeS003G035082P03LogDown + (1 : Rat))) = N3.frac (-276054065325) (1922969190227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082P03LogDown = ((q11EdgeS003G035082P03LogDown - (1 : Rat)) / (q11EdgeS003G035082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082P03LogDown = N3.frac (-276054065325) (1922969190227) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hInt23 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-276054065325 : Int) * 1922969190227 = (-276054065325 : Int) * 1922969190227 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082P03LogDown = q11EdgeS003G035082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082P03LogH0 : Rat := ((53607349688402580498035872691392375036915915668416496989001302360568779271164489813525108870550350826607429575826228354580348 : Rat) / 53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973)
def q11EdgeS003G035082P03LogH1 : Rat := ((14577592761144902925852582123627454395295213470741102174444911340160838551591089025820667109257610637 : Rat) / 43190734349001782503146269981001825993628799754431047413274776000707635367949453092164363606222195911)
def q11EdgeS003G035082P03LogH2 : Rat := ((3951606484981620419393096034139262202517676625347728149824074262685041791328 : Rat) / 19466805321849131233436211839153094117312447701416486433620490196291435222265)
def q11EdgeS003G035082P03LogH3 : Rat := ((152863390194195402268028992649196590819190837763751 : Rat) / 1052882795768066049867162789260809036193069066473757)
def q11EdgeS003G035082P03LogH4 : Rat := ((41361768195027259541627444 : Rat) / 366083240149666127118841371)
def q11EdgeS003G035082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P03LogP1 : Rat := ((76205846982459367355625 : Rat) / 3697810506562284112311529)
def q11EdgeS003G035082P03LogP2 : Rat := ((5807331114314011465146780472314913905219140625 : Rat) / 13673802542442416232041075185205312158351546317841)
def q11EdgeS003G035082P03LogP3 : Rat := ((442552586273888805948790390875806424775683572169179902265041259765625 : Rat) / 50563130706101639567366783997800244460551812211471393334079195315042688889)
def q11EdgeS003G035082P03LogP4 : Rat := ((33725094671279618099497852827847657983332265300314268694788559466444119884973803863525390625 : Rat) / 186972875969704686160806363554120458846877921014853019105085610392673746181599364035343565394901281)
def q11EdgeS003G035082P03LogP5 : Rat := ((2570049403988490374583079520437840829478783122947330199703036135635828904388580634575687224493712410831451416015625 : Rat) / 691390265202940803793821588020215958823493453403562564306956088653310007373106256010265240057349357276210727698655673168649)
def q11EdgeS003G035082P03LogP6 : Rat := ((195852791617707794773193820132132034844904725566910663194228267923071861634479733658457202370812248285168678401456830315649509429931640625 : Rat) / 2556630186802318487895346313648940461297839905567561546743722479656015278766611192027661965659991568067055005153645025991345642597024532411244054321)
theorem q11EdgeS003G035082P03LogH6_exact : hsum (q11EdgeS003G035082P03LogY ^ 2) 6 0 = q11EdgeS003G035082P03LogH6 := by
  have hBridge1 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hInt2 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276054065325 : Int) * (-276054065325 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1922969190227 * 1922969190227 := rfl
  have hBridge6 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03LogY ^ 2) = (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) := pow_two q11EdgeS003G035082P03LogY
  have hBridge8 : (q11EdgeS003G035082P03LogY ^ 2) = N3.frac (76205846982459367355625) (3697810506562284112311529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082P03LogH5_exact : hsum (q11EdgeS003G035082P03LogY ^ 2) 5 1 = q11EdgeS003G035082P03LogH5 := by
  have hBridge1 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hInt2 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276054065325 : Int) * (-276054065325 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1922969190227 * 1922969190227 := rfl
  have hBridge6 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03LogY ^ 2) = (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) := pow_two q11EdgeS003G035082P03LogY
  have hBridge8 : (q11EdgeS003G035082P03LogY ^ 2) = N3.frac (76205846982459367355625) (3697810506562284112311529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76205846982459367355625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3697810506562284112311529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH6)) = q11EdgeS003G035082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P03LogY ^ 2) 5 0 q11EdgeS003G035082P03LogH6 q11EdgeS003G035082P03LogH5 q11EdgeS003G035082P03LogH6_exact hBridge32
theorem q11EdgeS003G035082P03LogH4_exact : hsum (q11EdgeS003G035082P03LogY ^ 2) 4 2 = q11EdgeS003G035082P03LogH4 := by
  have hBridge1 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hInt2 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276054065325 : Int) * (-276054065325 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1922969190227 * 1922969190227 := rfl
  have hBridge6 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03LogY ^ 2) = (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) := pow_two q11EdgeS003G035082P03LogY
  have hBridge8 : (q11EdgeS003G035082P03LogY ^ 2) = N3.frac (76205846982459367355625) (3697810506562284112311529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P03LogH4 = N3.frac (41361768195027259541627444) (366083240149666127118841371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40675915572185125235426819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76205846982459367355625 : Int) * (1 : Int) * (40675915572185125235426819 : Int) = (76205846982459367355625 : Int) * 3697810506562284112311529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH5) = N3.frac (76205846982459367355625) (40675915572185125235426819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40675915572185125235426819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366083240149666127118841371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40675915572185125235426819 + (76205846982459367355625 : Int) * 9) * (366083240149666127118841371 : Int) = (41361768195027259541627444 : Int) * 9 * 40675915572185125235426819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH5)) = N3.frac (41361768195027259541627444) (366083240149666127118841371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366083240149666127118841371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366083240149666127118841371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41361768195027259541627444 : Int) * 366083240149666127118841371 = (41361768195027259541627444 : Int) * 366083240149666127118841371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH5)) = q11EdgeS003G035082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P03LogY ^ 2) 4 1 q11EdgeS003G035082P03LogH5 q11EdgeS003G035082P03LogH4 q11EdgeS003G035082P03LogH5_exact hBridge32
theorem q11EdgeS003G035082P03LogH3_exact : hsum (q11EdgeS003G035082P03LogY ^ 2) 3 3 = q11EdgeS003G035082P03LogH3 := by
  have hBridge1 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hInt2 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276054065325 : Int) * (-276054065325 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1922969190227 * 1922969190227 := rfl
  have hBridge6 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03LogY ^ 2) = (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) := pow_two q11EdgeS003G035082P03LogY
  have hBridge8 : (q11EdgeS003G035082P03LogY ^ 2) = N3.frac (76205846982459367355625) (3697810506562284112311529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P03LogH3 = N3.frac (152863390194195402268028992649196590819190837763751) (1052882795768066049867162789260809036193069066473757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P03LogH4 = N3.frac (41361768195027259541627444) (366083240149666127118841371) := rfl
  have hInt19 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366083240149666127118841371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150411827966866578552451827037258433741867009496251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76205846982459367355625 : Int) * (41361768195027259541627444 : Int) * (150411827966866578552451827037258433741867009496251 : Int) = (350223175332689102225309373134022439617689752500 : Int) * 3697810506562284112311529 * 366083240149666127118841371 := rfl
  have hBridge23 : ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH4) = N3.frac (350223175332689102225309373134022439617689752500) (150411827966866578552451827037258433741867009496251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150411827966866578552451827037258433741867009496251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1052882795768066049867162789260809036193069066473757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150411827966866578552451827037258433741867009496251 + (350223175332689102225309373134022439617689752500 : Int) * 7) * (1052882795768066049867162789260809036193069066473757 : Int) = (152863390194195402268028992649196590819190837763751 : Int) * 7 * 150411827966866578552451827037258433741867009496251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH4)) = N3.frac (152863390194195402268028992649196590819190837763751) (1052882795768066049867162789260809036193069066473757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1052882795768066049867162789260809036193069066473757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1052882795768066049867162789260809036193069066473757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152863390194195402268028992649196590819190837763751 : Int) * 1052882795768066049867162789260809036193069066473757 = (152863390194195402268028992649196590819190837763751 : Int) * 1052882795768066049867162789260809036193069066473757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH4)) = q11EdgeS003G035082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P03LogY ^ 2) 3 2 q11EdgeS003G035082P03LogH4 q11EdgeS003G035082P03LogH3 q11EdgeS003G035082P03LogH4_exact hBridge32
theorem q11EdgeS003G035082P03LogH2_exact : hsum (q11EdgeS003G035082P03LogY ^ 2) 2 4 = q11EdgeS003G035082P03LogH2 := by
  have hBridge1 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hInt2 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276054065325 : Int) * (-276054065325 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1922969190227 * 1922969190227 := rfl
  have hBridge6 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03LogY ^ 2) = (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) := pow_two q11EdgeS003G035082P03LogY
  have hBridge8 : (q11EdgeS003G035082P03LogY ^ 2) = N3.frac (76205846982459367355625) (3697810506562284112311529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P03LogH2 = N3.frac (3951606484981620419393096034139262202517676625347728149824074262685041791328) (19466805321849131233436211839153094117312447701416486433620490196291435222265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P03LogH3 = N3.frac (152863390194195402268028992649196590819190837763751) (1052882795768066049867162789260809036193069066473757) := rfl
  have hInt19 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1052882795768066049867162789260809036193069066473757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3893361064369826246687242367830618823462489540283297286724098039258287044453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76205846982459367355625 : Int) * (152863390194195402268028992649196590819190837763751 : Int) * (3893361064369826246687242367830618823462489540283297286724098039258287044453 : Int) = (11649084122358834541170733261728675811037417012886172619995244685350949375 : Int) * 3697810506562284112311529 * 1052882795768066049867162789260809036193069066473757 := rfl
  have hBridge23 : ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH3) = N3.frac (11649084122358834541170733261728675811037417012886172619995244685350949375) (3893361064369826246687242367830618823462489540283297286724098039258287044453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3893361064369826246687242367830618823462489540283297286724098039258287044453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19466805321849131233436211839153094117312447701416486433620490196291435222265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3893361064369826246687242367830618823462489540283297286724098039258287044453 + (11649084122358834541170733261728675811037417012886172619995244685350949375 : Int) * 5) * (19466805321849131233436211839153094117312447701416486433620490196291435222265 : Int) = (3951606484981620419393096034139262202517676625347728149824074262685041791328 : Int) * 5 * 3893361064369826246687242367830618823462489540283297286724098039258287044453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH3)) = N3.frac (3951606484981620419393096034139262202517676625347728149824074262685041791328) (19466805321849131233436211839153094117312447701416486433620490196291435222265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19466805321849131233436211839153094117312447701416486433620490196291435222265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19466805321849131233436211839153094117312447701416486433620490196291435222265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3951606484981620419393096034139262202517676625347728149824074262685041791328 : Int) * 19466805321849131233436211839153094117312447701416486433620490196291435222265 = (3951606484981620419393096034139262202517676625347728149824074262685041791328 : Int) * 19466805321849131233436211839153094117312447701416486433620490196291435222265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH3)) = q11EdgeS003G035082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P03LogY ^ 2) 2 3 q11EdgeS003G035082P03LogH3 q11EdgeS003G035082P03LogH2 q11EdgeS003G035082P03LogH3_exact hBridge32
theorem q11EdgeS003G035082P03LogH1_exact : hsum (q11EdgeS003G035082P03LogY ^ 2) 1 5 = q11EdgeS003G035082P03LogH1 := by
  have hBridge1 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hInt2 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276054065325 : Int) * (-276054065325 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1922969190227 * 1922969190227 := rfl
  have hBridge6 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03LogY ^ 2) = (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) := pow_two q11EdgeS003G035082P03LogY
  have hBridge8 : (q11EdgeS003G035082P03LogY ^ 2) = N3.frac (76205846982459367355625) (3697810506562284112311529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P03LogH1 = N3.frac (14577592761144902925852582123627454395295213470741102174444911340160838551591089025820667109257610637) (43190734349001782503146269981001825993628799754431047413274776000707635367949453092164363606222195911) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P03LogH2 = N3.frac (3951606484981620419393096034139262202517676625347728149824074262685041791328) (19466805321849131233436211839153094117312447701416486433620490196291435222265) := rfl
  have hInt19 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19466805321849131233436211839153094117312447701416486433620490196291435222265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14396911449667260834382089993667275331209599918143682471091592000235878455983151030721454535407398637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76205846982459367355625 : Int) * (3951606484981620419393096034139262202517676625347728149824074262685041791328 : Int) * (14396911449667260834382089993667275331209599918143682471091592000235878455983151030721454535407398637 : Int) = (60227103825880697156830709986726354695204517532473234451106446641653365202645998366404191283404000 : Int) * 3697810506562284112311529 * 19466805321849131233436211839153094117312447701416486433620490196291435222265 := rfl
  have hBridge23 : ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH2) = N3.frac (60227103825880697156830709986726354695204517532473234451106446641653365202645998366404191283404000) (14396911449667260834382089993667275331209599918143682471091592000235878455983151030721454535407398637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14396911449667260834382089993667275331209599918143682471091592000235878455983151030721454535407398637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43190734349001782503146269981001825993628799754431047413274776000707635367949453092164363606222195911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14396911449667260834382089993667275331209599918143682471091592000235878455983151030721454535407398637 + (60227103825880697156830709986726354695204517532473234451106446641653365202645998366404191283404000 : Int) * 3) * (43190734349001782503146269981001825993628799754431047413274776000707635367949453092164363606222195911 : Int) = (14577592761144902925852582123627454395295213470741102174444911340160838551591089025820667109257610637 : Int) * 3 * 14396911449667260834382089993667275331209599918143682471091592000235878455983151030721454535407398637 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH2)) = N3.frac (14577592761144902925852582123627454395295213470741102174444911340160838551591089025820667109257610637) (43190734349001782503146269981001825993628799754431047413274776000707635367949453092164363606222195911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43190734349001782503146269981001825993628799754431047413274776000707635367949453092164363606222195911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43190734349001782503146269981001825993628799754431047413274776000707635367949453092164363606222195911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14577592761144902925852582123627454395295213470741102174444911340160838551591089025820667109257610637 : Int) * 43190734349001782503146269981001825993628799754431047413274776000707635367949453092164363606222195911 = (14577592761144902925852582123627454395295213470741102174444911340160838551591089025820667109257610637 : Int) * 43190734349001782503146269981001825993628799754431047413274776000707635367949453092164363606222195911 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH2)) = q11EdgeS003G035082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P03LogY ^ 2) 1 4 q11EdgeS003G035082P03LogH2 q11EdgeS003G035082P03LogH1 q11EdgeS003G035082P03LogH2_exact hBridge32
theorem q11EdgeS003G035082P03LogH0_exact : hsum (q11EdgeS003G035082P03LogY ^ 2) 0 6 = q11EdgeS003G035082P03LogH0 := by
  have hBridge1 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hInt2 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276054065325 : Int) * (-276054065325 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1922969190227 * 1922969190227 := rfl
  have hBridge6 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03LogY ^ 2) = (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) := pow_two q11EdgeS003G035082P03LogY
  have hBridge8 : (q11EdgeS003G035082P03LogY ^ 2) = N3.frac (76205846982459367355625) (3697810506562284112311529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P03LogH0 = N3.frac (53607349688402580498035872691392375036915915668416496989001302360568779271164489813525108870550350826607429575826228354580348) (53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P03LogH1 = N3.frac (14577592761144902925852582123627454395295213470741102174444911340160838551591089025820667109257610637) (43190734349001782503146269981001825993628799754431047413274776000707635367949453092164363606222195911) := rfl
  have hInt19 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43190734349001782503146269981001825993628799754431047413274776000707635367949453092164363606222195911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76205846982459367355625 : Int) * (14577592761144902925852582123627454395295213470741102174444911340160838551591089025820667109257610637 : Int) * (53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973 : Int) = (370299267776138605911610413835746207506919756342179537365683534263908703435308100734685386134450316339203543029741520594375 : Int) * 3697810506562284112311529 * 43190734349001782503146269981001825993628799754431047413274776000707635367949453092164363606222195911 := rfl
  have hBridge23 : ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH1) = N3.frac (370299267776138605911610413835746207506919756342179537365683534263908703435308100734685386134450316339203543029741520594375) (53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973 + (370299267776138605911610413835746207506919756342179537365683534263908703435308100734685386134450316339203543029741520594375 : Int) * 1) * (53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973 : Int) = (53607349688402580498035872691392375036915915668416496989001302360568779271164489813525108870550350826607429575826228354580348 : Int) * 1 * 53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH1)) = N3.frac (53607349688402580498035872691392375036915915668416496989001302360568779271164489813525108870550350826607429575826228354580348) (53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53607349688402580498035872691392375036915915668416496989001302360568779271164489813525108870550350826607429575826228354580348 : Int) * 53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973 = (53607349688402580498035872691392375036915915668416496989001302360568779271164489813525108870550350826607429575826228354580348 : Int) * 53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P03LogY ^ 2) * q11EdgeS003G035082P03LogH1)) = q11EdgeS003G035082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P03LogY ^ 2) 0 5 q11EdgeS003G035082P03LogH1 q11EdgeS003G035082P03LogH0 q11EdgeS003G035082P03LogH1_exact hBridge32
theorem q11EdgeS003G035082P03LogP0_exact : (q11EdgeS003G035082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P03LogP0 := by
  have hBridge1 : q11EdgeS003G035082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082P03LogP1_exact : (q11EdgeS003G035082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P03LogP1 := by
  have hBridge1 : q11EdgeS003G035082P03LogP1 = N3.frac (76205846982459367355625) (3697810506562284112311529) := rfl
  have hBridge2 : q11EdgeS003G035082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hInt4 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276054065325 : Int) * (-276054065325 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1922969190227 * 1922969190227 := rfl
  have hBridge8 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P03LogY ^ 2) = (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) := pow_two q11EdgeS003G035082P03LogY
  have hBridge10 : (q11EdgeS003G035082P03LogY ^ 2) = N3.frac (76205846982459367355625) (3697810506562284112311529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76205846982459367355625 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1 * 3697810506562284112311529 := rfl
  have hBridge15 : (q11EdgeS003G035082P03LogP0 * (q11EdgeS003G035082P03LogY ^ 2)) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76205846982459367355625 : Int) * 3697810506562284112311529 = (76205846982459367355625 : Int) * 3697810506562284112311529 := rfl
  have hBridge19 : (q11EdgeS003G035082P03LogP0 * (q11EdgeS003G035082P03LogY ^ 2)) = q11EdgeS003G035082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P03LogY ^ 2) 0 q11EdgeS003G035082P03LogP0 q11EdgeS003G035082P03LogP1 q11EdgeS003G035082P03LogP0_exact hBridge19
theorem q11EdgeS003G035082P03LogP2_exact : (q11EdgeS003G035082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P03LogP2 := by
  have hBridge1 : q11EdgeS003G035082P03LogP2 = N3.frac (5807331114314011465146780472314913905219140625) (13673802542442416232041075185205312158351546317841) := rfl
  have hBridge2 : q11EdgeS003G035082P03LogP1 = N3.frac (76205846982459367355625) (3697810506562284112311529) := rfl
  have hBridge3 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hInt4 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276054065325 : Int) * (-276054065325 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1922969190227 * 1922969190227 := rfl
  have hBridge8 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P03LogY ^ 2) = (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) := pow_two q11EdgeS003G035082P03LogY
  have hBridge10 : (q11EdgeS003G035082P03LogY ^ 2) = N3.frac (76205846982459367355625) (3697810506562284112311529) := hBridge9.trans hBridge8
  have hInt11 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13673802542442416232041075185205312158351546317841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76205846982459367355625 : Int) * (76205846982459367355625 : Int) * (13673802542442416232041075185205312158351546317841 : Int) = (5807331114314011465146780472314913905219140625 : Int) * 3697810506562284112311529 * 3697810506562284112311529 := rfl
  have hBridge15 : (q11EdgeS003G035082P03LogP1 * (q11EdgeS003G035082P03LogY ^ 2)) = N3.frac (5807331114314011465146780472314913905219140625) (13673802542442416232041075185205312158351546317841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13673802542442416232041075185205312158351546317841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13673802542442416232041075185205312158351546317841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5807331114314011465146780472314913905219140625 : Int) * 13673802542442416232041075185205312158351546317841 = (5807331114314011465146780472314913905219140625 : Int) * 13673802542442416232041075185205312158351546317841 := rfl
  have hBridge19 : (q11EdgeS003G035082P03LogP1 * (q11EdgeS003G035082P03LogY ^ 2)) = q11EdgeS003G035082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P03LogY ^ 2) 1 q11EdgeS003G035082P03LogP1 q11EdgeS003G035082P03LogP2 q11EdgeS003G035082P03LogP1_exact hBridge19
theorem q11EdgeS003G035082P03LogP3_exact : (q11EdgeS003G035082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P03LogP3 := by
  have hBridge1 : q11EdgeS003G035082P03LogP3 = N3.frac (442552586273888805948790390875806424775683572169179902265041259765625) (50563130706101639567366783997800244460551812211471393334079195315042688889) := rfl
  have hBridge2 : q11EdgeS003G035082P03LogP2 = N3.frac (5807331114314011465146780472314913905219140625) (13673802542442416232041075185205312158351546317841) := rfl
  have hBridge3 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hInt4 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276054065325 : Int) * (-276054065325 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1922969190227 * 1922969190227 := rfl
  have hBridge8 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P03LogY ^ 2) = (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) := pow_two q11EdgeS003G035082P03LogY
  have hBridge10 : (q11EdgeS003G035082P03LogY ^ 2) = N3.frac (76205846982459367355625) (3697810506562284112311529) := hBridge9.trans hBridge8
  have hInt11 : (13673802542442416232041075185205312158351546317841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50563130706101639567366783997800244460551812211471393334079195315042688889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5807331114314011465146780472314913905219140625 : Int) * (76205846982459367355625 : Int) * (50563130706101639567366783997800244460551812211471393334079195315042688889 : Int) = (442552586273888805948790390875806424775683572169179902265041259765625 : Int) * 13673802542442416232041075185205312158351546317841 * 3697810506562284112311529 := rfl
  have hBridge15 : (q11EdgeS003G035082P03LogP2 * (q11EdgeS003G035082P03LogY ^ 2)) = N3.frac (442552586273888805948790390875806424775683572169179902265041259765625) (50563130706101639567366783997800244460551812211471393334079195315042688889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50563130706101639567366783997800244460551812211471393334079195315042688889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50563130706101639567366783997800244460551812211471393334079195315042688889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (442552586273888805948790390875806424775683572169179902265041259765625 : Int) * 50563130706101639567366783997800244460551812211471393334079195315042688889 = (442552586273888805948790390875806424775683572169179902265041259765625 : Int) * 50563130706101639567366783997800244460551812211471393334079195315042688889 := rfl
  have hBridge19 : (q11EdgeS003G035082P03LogP2 * (q11EdgeS003G035082P03LogY ^ 2)) = q11EdgeS003G035082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P03LogY ^ 2) 2 q11EdgeS003G035082P03LogP2 q11EdgeS003G035082P03LogP3 q11EdgeS003G035082P03LogP2_exact hBridge19
theorem q11EdgeS003G035082P03LogP4_exact : (q11EdgeS003G035082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P03LogP4 := by
  have hBridge1 : q11EdgeS003G035082P03LogP4 = N3.frac (33725094671279618099497852827847657983332265300314268694788559466444119884973803863525390625) (186972875969704686160806363554120458846877921014853019105085610392673746181599364035343565394901281) := rfl
  have hBridge2 : q11EdgeS003G035082P03LogP3 = N3.frac (442552586273888805948790390875806424775683572169179902265041259765625) (50563130706101639567366783997800244460551812211471393334079195315042688889) := rfl
  have hBridge3 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hInt4 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276054065325 : Int) * (-276054065325 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1922969190227 * 1922969190227 := rfl
  have hBridge8 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P03LogY ^ 2) = (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) := pow_two q11EdgeS003G035082P03LogY
  have hBridge10 : (q11EdgeS003G035082P03LogY ^ 2) = N3.frac (76205846982459367355625) (3697810506562284112311529) := hBridge9.trans hBridge8
  have hInt11 : (50563130706101639567366783997800244460551812211471393334079195315042688889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (186972875969704686160806363554120458846877921014853019105085610392673746181599364035343565394901281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (442552586273888805948790390875806424775683572169179902265041259765625 : Int) * (76205846982459367355625 : Int) * (186972875969704686160806363554120458846877921014853019105085610392673746181599364035343565394901281 : Int) = (33725094671279618099497852827847657983332265300314268694788559466444119884973803863525390625 : Int) * 50563130706101639567366783997800244460551812211471393334079195315042688889 * 3697810506562284112311529 := rfl
  have hBridge15 : (q11EdgeS003G035082P03LogP3 * (q11EdgeS003G035082P03LogY ^ 2)) = N3.frac (33725094671279618099497852827847657983332265300314268694788559466444119884973803863525390625) (186972875969704686160806363554120458846877921014853019105085610392673746181599364035343565394901281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186972875969704686160806363554120458846877921014853019105085610392673746181599364035343565394901281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (186972875969704686160806363554120458846877921014853019105085610392673746181599364035343565394901281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33725094671279618099497852827847657983332265300314268694788559466444119884973803863525390625 : Int) * 186972875969704686160806363554120458846877921014853019105085610392673746181599364035343565394901281 = (33725094671279618099497852827847657983332265300314268694788559466444119884973803863525390625 : Int) * 186972875969704686160806363554120458846877921014853019105085610392673746181599364035343565394901281 := rfl
  have hBridge19 : (q11EdgeS003G035082P03LogP3 * (q11EdgeS003G035082P03LogY ^ 2)) = q11EdgeS003G035082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P03LogY ^ 2) 3 q11EdgeS003G035082P03LogP3 q11EdgeS003G035082P03LogP4 q11EdgeS003G035082P03LogP3_exact hBridge19
theorem q11EdgeS003G035082P03LogP5_exact : (q11EdgeS003G035082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P03LogP5 := by
  have hBridge1 : q11EdgeS003G035082P03LogP5 = N3.frac (2570049403988490374583079520437840829478783122947330199703036135635828904388580634575687224493712410831451416015625) (691390265202940803793821588020215958823493453403562564306956088653310007373106256010265240057349357276210727698655673168649) := rfl
  have hBridge2 : q11EdgeS003G035082P03LogP4 = N3.frac (33725094671279618099497852827847657983332265300314268694788559466444119884973803863525390625) (186972875969704686160806363554120458846877921014853019105085610392673746181599364035343565394901281) := rfl
  have hBridge3 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hInt4 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276054065325 : Int) * (-276054065325 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1922969190227 * 1922969190227 := rfl
  have hBridge8 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P03LogY ^ 2) = (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) := pow_two q11EdgeS003G035082P03LogY
  have hBridge10 : (q11EdgeS003G035082P03LogY ^ 2) = N3.frac (76205846982459367355625) (3697810506562284112311529) := hBridge9.trans hBridge8
  have hInt11 : (186972875969704686160806363554120458846877921014853019105085610392673746181599364035343565394901281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (691390265202940803793821588020215958823493453403562564306956088653310007373106256010265240057349357276210727698655673168649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33725094671279618099497852827847657983332265300314268694788559466444119884973803863525390625 : Int) * (76205846982459367355625 : Int) * (691390265202940803793821588020215958823493453403562564306956088653310007373106256010265240057349357276210727698655673168649 : Int) = (2570049403988490374583079520437840829478783122947330199703036135635828904388580634575687224493712410831451416015625 : Int) * 186972875969704686160806363554120458846877921014853019105085610392673746181599364035343565394901281 * 3697810506562284112311529 := rfl
  have hBridge15 : (q11EdgeS003G035082P03LogP4 * (q11EdgeS003G035082P03LogY ^ 2)) = N3.frac (2570049403988490374583079520437840829478783122947330199703036135635828904388580634575687224493712410831451416015625) (691390265202940803793821588020215958823493453403562564306956088653310007373106256010265240057349357276210727698655673168649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (691390265202940803793821588020215958823493453403562564306956088653310007373106256010265240057349357276210727698655673168649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (691390265202940803793821588020215958823493453403562564306956088653310007373106256010265240057349357276210727698655673168649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2570049403988490374583079520437840829478783122947330199703036135635828904388580634575687224493712410831451416015625 : Int) * 691390265202940803793821588020215958823493453403562564306956088653310007373106256010265240057349357276210727698655673168649 = (2570049403988490374583079520437840829478783122947330199703036135635828904388580634575687224493712410831451416015625 : Int) * 691390265202940803793821588020215958823493453403562564306956088653310007373106256010265240057349357276210727698655673168649 := rfl
  have hBridge19 : (q11EdgeS003G035082P03LogP4 * (q11EdgeS003G035082P03LogY ^ 2)) = q11EdgeS003G035082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P03LogY ^ 2) 4 q11EdgeS003G035082P03LogP4 q11EdgeS003G035082P03LogP5 q11EdgeS003G035082P03LogP4_exact hBridge19
theorem q11EdgeS003G035082P03LogP6_exact : (q11EdgeS003G035082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P03LogP6 := by
  have hBridge1 : q11EdgeS003G035082P03LogP6 = N3.frac (195852791617707794773193820132132034844904725566910663194228267923071861634479733658457202370812248285168678401456830315649509429931640625) (2556630186802318487895346313648940461297839905567561546743722479656015278766611192027661965659991568067055005153645025991345642597024532411244054321) := rfl
  have hBridge2 : q11EdgeS003G035082P03LogP5 = N3.frac (2570049403988490374583079520437840829478783122947330199703036135635828904388580634575687224493712410831451416015625) (691390265202940803793821588020215958823493453403562564306956088653310007373106256010265240057349357276210727698655673168649) := rfl
  have hBridge3 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hInt4 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276054065325 : Int) * (-276054065325 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1922969190227 * 1922969190227 := rfl
  have hBridge8 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P03LogY ^ 2) = (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) := pow_two q11EdgeS003G035082P03LogY
  have hBridge10 : (q11EdgeS003G035082P03LogY ^ 2) = N3.frac (76205846982459367355625) (3697810506562284112311529) := hBridge9.trans hBridge8
  have hInt11 : (691390265202940803793821588020215958823493453403562564306956088653310007373106256010265240057349357276210727698655673168649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2556630186802318487895346313648940461297839905567561546743722479656015278766611192027661965659991568067055005153645025991345642597024532411244054321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2570049403988490374583079520437840829478783122947330199703036135635828904388580634575687224493712410831451416015625 : Int) * (76205846982459367355625 : Int) * (2556630186802318487895346313648940461297839905567561546743722479656015278766611192027661965659991568067055005153645025991345642597024532411244054321 : Int) = (195852791617707794773193820132132034844904725566910663194228267923071861634479733658457202370812248285168678401456830315649509429931640625 : Int) * 691390265202940803793821588020215958823493453403562564306956088653310007373106256010265240057349357276210727698655673168649 * 3697810506562284112311529 := rfl
  have hBridge15 : (q11EdgeS003G035082P03LogP5 * (q11EdgeS003G035082P03LogY ^ 2)) = N3.frac (195852791617707794773193820132132034844904725566910663194228267923071861634479733658457202370812248285168678401456830315649509429931640625) (2556630186802318487895346313648940461297839905567561546743722479656015278766611192027661965659991568067055005153645025991345642597024532411244054321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2556630186802318487895346313648940461297839905567561546743722479656015278766611192027661965659991568067055005153645025991345642597024532411244054321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2556630186802318487895346313648940461297839905567561546743722479656015278766611192027661965659991568067055005153645025991345642597024532411244054321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (195852791617707794773193820132132034844904725566910663194228267923071861634479733658457202370812248285168678401456830315649509429931640625 : Int) * 2556630186802318487895346313648940461297839905567561546743722479656015278766611192027661965659991568067055005153645025991345642597024532411244054321 = (195852791617707794773193820132132034844904725566910663194228267923071861634479733658457202370812248285168678401456830315649509429931640625 : Int) * 2556630186802318487895346313648940461297839905567561546743722479656015278766611192027661965659991568067055005153645025991345642597024532411244054321 := rfl
  have hBridge19 : (q11EdgeS003G035082P03LogP5 * (q11EdgeS003G035082P03LogY ^ 2)) = q11EdgeS003G035082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P03LogY ^ 2) 5 q11EdgeS003G035082P03LogP5 q11EdgeS003G035082P03LogP6 q11EdgeS003G035082P03LogP5_exact hBridge19
def q11EdgeS003G035082P03LogPositive : QI := ⟨((150795956899 : Rat) / 137438953472), ((1206367655243 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G035082P03LogPositive_exact : logPos q11EdgeS003G035082P03LogArgument q11EdgeS003G035082P03LogK = q11EdgeS003G035082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082P03LogArgument q11EdgeS003G035082P03LogK q11EdgeS003G035082P03LogDown q11EdgeS003G035082P03LogUp q11EdgeS003G035082P03LogY q11EdgeS003G035082P03LogH0 q11EdgeS003G035082P03LogP6 q11EdgeS003G035082P03LogPositive
    q11EdgeS003G035082P03LogDown_exact q11EdgeS003G035082P03LogUp_exact q11EdgeS003G035082P03LogY_exact q11EdgeS003G035082P03LogH0_exact q11EdgeS003G035082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P03LogDown = N3.frac (823457562451) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082P03LogUp = N3.frac (205864390613) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G035082P03LogY = N3.frac (-276054065325) (1922969190227) := rfl
  have hBridge7 : q11EdgeS003G035082P03LogH0 = N3.frac (53607349688402580498035872691392375036915915668416496989001302360568779271164489813525108870550350826607429575826228354580348) (53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973) := rfl
  have hBridge8 : q11EdgeS003G035082P03LogP6 = N3.frac (195852791617707794773193820132132034844904725566910663194228267923071861634479733658457202370812248285168678401456830315649509429931640625) (2556630186802318487895346313648940461297839905567561546743722479656015278766611192027661965659991568067055005153645025991345642597024532411244054321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (823457562451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823457562450 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1922969190227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922969190226 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-276054065325 : Int) * 1 < (0 : Int) * 1922969190227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276054065324 rfl
  have hBridge16 : q11EdgeS003G035082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G035082P03LogY) = N3.frac (276054065325) (1922969190227) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-276054065325) (1922969190227))
  have hInt18 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102373207737425998703362462320732833256224619792030703521815480171089513122252230316481937536387647958313486712854461031440473482486685871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-276054065325 : Int) * (53607349688402580498035872691392375036915915668416496989001302360568779271164489813525108870550350826607429575826228354580348 : Int) * (102373207737425998703362462320732833256224619792030703521815480171089513122252230316481937536387647958313486712854461031440473482486685871 : Int) = (-14798526812782404351703365834143014263647685470461238699109431328354530497077547959803157472678643515789955112255470683043690649753233100 : Int) * 1922969190227 * 53237050420626441892124262277556628829408995912074317451635618826304870567729181712790423484415900510268226032796486833985973 := rfl
  have hBridge22 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogH0) = N3.frac (-14798526812782404351703365834143014263647685470461238699109431328354530497077547959803157472678643515789955112255470683043690649753233100) (102373207737425998703362462320732833256224619792030703521815480171089513122252230316481937536387647958313486712854461031440473482486685871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102373207737425998703362462320732833256224619792030703521815480171089513122252230316481937536387647958313486712854461031440473482486685871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102373207737425998703362462320732833256224619792030703521815480171089513122252230316481937536387647958313486712854461031440473482486685871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14798526812782404351703365834143014263647685470461238699109431328354530497077547959803157472678643515789955112255470683043690649753233100 : Int) * (102373207737425998703362462320732833256224619792030703521815480171089513122252230316481937536387647958313486712854461031440473482486685871 : Int) = (-29597053625564808703406731668286028527295370940922477398218862656709060994155095919606314945357287031579910224510941366087381299506466200 : Int) * 1 * 102373207737425998703362462320732833256224619792030703521815480171089513122252230316481937536387647958313486712854461031440473482486685871 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogH0)) = N3.frac (-29597053625564808703406731668286028527295370940922477398218862656709060994155095919606314945357287031579910224510941366087381299506466200) (102373207737425998703362462320732833256224619792030703521815480171089513122252230316481937536387647958313486712854461031440473482486685871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2556630186802318487895346313648940461297839905567561546743722479656015278766611192027661965659991568067055005153645025991345642597024532411244054321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4916321080025158125194265202279232596418443036673539976380759625399744182119369991258388328289281067257552714896972087347984298254865222370503294887321770320867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276054065325 : Int) * (195852791617707794773193820132132034844904725566910663194228267923071861634479733658457202370812248285168678401456830315649509429931640625 : Int) * (4916321080025158125194265202279232596418443036673539976380759625399744182119369991258388328289281067257552714896972087347984298254865222370503294887321770320867 : Int) = (54065959331318320005080940381641876878600505355049153875858563436197281766314029667740345781988949261424073576079680411123750045974552631378173828125 : Int) * 1922969190227 * 2556630186802318487895346313648940461297839905567561546743722479656015278766611192027661965659991568067055005153645025991345642597024532411244054321 := rfl
  have hBridge32 : ((-q11EdgeS003G035082P03LogY) * q11EdgeS003G035082P03LogP6) = N3.frac (54065959331318320005080940381641876878600505355049153875858563436197281766314029667740345781988949261424073576079680411123750045974552631378173828125) (4916321080025158125194265202279232596418443036673539976380759625399744182119369991258388328289281067257552714896972087347984298254865222370503294887321770320867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1922969190227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-276054065325 : Int) * (-276054065325 : Int) * (3697810506562284112311529 : Int) = (76205846982459367355625 : Int) * 1922969190227 * 1922969190227 := rfl
  have hBridge37 : (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) = N3.frac (76205846982459367355625) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G035082P03LogY ^ 2) = (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogY) := pow_two q11EdgeS003G035082P03LogY
  have hBridge39 : (q11EdgeS003G035082P03LogY ^ 2) = N3.frac (76205846982459367355625) (3697810506562284112311529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3697810506562284112311529 - (76205846982459367355625 : Int) * 1) * (3697810506562284112311529 : Int) = (3621604659579824744955904 : Int) * 1 * 3697810506562284112311529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G035082P03LogY ^ 2)) = N3.frac (3621604659579824744955904) (3697810506562284112311529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4916321080025158125194265202279232596418443036673539976380759625399744182119369991258388328289281067257552714896972087347984298254865222370503294887321770320867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3697810506562284112311529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4815003716337602138162289093410856035504945141646038074857458779133737333173335997298334020382143665675146362893281163628190893830092411193542577550181103828992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3621604659579824744955904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (54065959331318320005080940381641876878600505355049153875858563436197281766314029667740345781988949261424073576079680411123750045974552631378173828125 : Int) * 3697810506562284112311529 * (4815003716337602138162289093410856035504945141646038074857458779133737333173335997298334020382143665675146362893281163628190893830092411193542577550181103828992 : Int) = (54065959331318320005080940381641876878600505355049153875858563436197281766314029667740345781988949261424073576079680411123750045974552631378173828125 : Int) * 4916321080025158125194265202279232596418443036673539976380759625399744182119369991258388328289281067257552714896972087347984298254865222370503294887321770320867 * (3621604659579824744955904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G035082P03LogY) * q11EdgeS003G035082P03LogP6) / ((1 : Rat) - (q11EdgeS003G035082P03LogY ^ 2))) = N3.frac (54065959331318320005080940381641876878600505355049153875858563436197281766314029667740345781988949261424073576079680411123750045974552631378173828125) (4815003716337602138162289093410856035504945141646038074857458779133737333173335997298334020382143665675146362893281163628190893830092411193542577550181103828992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4815003716337602138162289093410856035504945141646038074857458779133737333173335997298334020382143665675146362893281163628190893830092411193542577550181103828992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2407501858168801069081144546705428017752472570823019037428729389566868666586667998649167010191071832837573181446640581814095446915046205596771288775090551914496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (54065959331318320005080940381641876878600505355049153875858563436197281766314029667740345781988949261424073576079680411123750045974552631378173828125 : Int) * (2407501858168801069081144546705428017752472570823019037428729389566868666586667998649167010191071832837573181446640581814095446915046205596771288775090551914496 : Int) = (54065959331318320005080940381641876878600505355049153875858563436197281766314029667740345781988949261424073576079680411123750045974552631378173828125 : Int) * 1 * 4815003716337602138162289093410856035504945141646038074857458779133737333173335997298334020382143665675146362893281163628190893830092411193542577550181103828992 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G035082P03LogY) * q11EdgeS003G035082P03LogP6) / ((1 : Rat) - (q11EdgeS003G035082P03LogY ^ 2)))) = N3.frac (54065959331318320005080940381641876878600505355049153875858563436197281766314029667740345781988949261424073576079680411123750045974552631378173828125) (2407501858168801069081144546705428017752472570823019037428729389566868666586667998649167010191071832837573181446640581814095446915046205596771288775090551914496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G035082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G035082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G035082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G035082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((205864390613 : Int) * 1099511627776 - (823457562451 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G035082P03LogUp - q11EdgeS003G035082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823457562451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (823457562451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (823457562451 : Int) = (1 : Int) * 1099511627776 * (823457562451 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G035082P03LogUp - q11EdgeS003G035082P03LogDown) / q11EdgeS003G035082P03LogDown) = N3.frac (1) (823457562451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (102373207737425998703362462320732833256224619792030703521815480171089513122252230316481937536387647958313486712854461031440473482486685871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2407501858168801069081144546705428017752472570823019037428729389566868666586667998649167010191071832837573181446640581814095446915046205596771288775090551914496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29597053625564808703406731668286028527295370940922477398218862656709060994155095919606314945357287031579910224510941366087381299506466200 : Int) * 2407501858168801069081144546705428017752472570823019037428729389566868666586667998649167010191071832837573181446640581814095446915046205596771288775090551914496 - (54065959331318320005080940381641876878600505355049153875858563436197281766314029667740345781988949261424073576079680411123750045974552631378173828125 : Int) * 102373207737425998703362462320732833256224619792030703521815480171089513122252230316481937536387647958313486712854461031440473482486685871) * (185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192 : Int) = (-53594413664252807256806959436681835647047310473169779504725184920640234801943071702732831224598651668753449504648511021359778552378341468425611564857660317988025 : Int) * 102373207737425998703362462320732833256224619792030703521815480171089513122252230316481937536387647958313486712854461031440473482486685871 * 2407501858168801069081144546705428017752472570823019037428729389566868666586667998649167010191071832837573181446640581814095446915046205596771288775090551914496 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P03LogY) * q11EdgeS003G035082P03LogP6) / ((1 : Rat) - (q11EdgeS003G035082P03LogY ^ 2))))) = N3.frac (-53594413664252807256806959436681835647047310473169779504725184920640234801943071702732831224598651668753449504648511021359778552378341468425611564857660317988025) (185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G035082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (88394948520182458076118531273039797481031602837263329449659425257038539565645902584069185154300942959066932187743818664400744158009795108295149438706384896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-53594413664252807256806959436681835647047310473169779504725184920640234801943071702732831224598651668753449504648511021359778552378341468425611564857660317988025 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192) * (88394948520182458076118531273039797481031602837263329449659425257038539565645902584069185154300942959066932187743818664400744158009795108295149438706384896000000000000000000000 : Int) = (96985610777786921320517317942306773271858910133024269678636089156588539813721149215097290126943959344299454356762270543291220058746809019259388640125416259276889322484163153139 : Int) * 185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P03LogY) * q11EdgeS003G035082P03LogP6) / ((1 : Rat) - (q11EdgeS003G035082P03LogY ^ 2))))) + ((q11EdgeS003G035082P03LogK : Rat) * L2.lo)) = N3.frac (96985610777786921320517317942306773271858910133024269678636089156588539813721149215097290126943959344299454356762270543291220058746809019259388640125416259276889322484163153139) (88394948520182458076118531273039797481031602837263329449659425257038539565645902584069185154300942959066932187743818664400744158009795108295149438706384896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (102373207737425998703362462320732833256224619792030703521815480171089513122252230316481937536387647958313486712854461031440473482486685871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2407501858168801069081144546705428017752472570823019037428729389566868666586667998649167010191071832837573181446640581814095446915046205596771288775090551914496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29597053625564808703406731668286028527295370940922477398218862656709060994155095919606314945357287031579910224510941366087381299506466200 : Int) * 2407501858168801069081144546705428017752472570823019037428729389566868666586667998649167010191071832837573181446640581814095446915046205596771288775090551914496 + (54065959331318320005080940381641876878600505355049153875858563436197281766314029667740345781988949261424073576079680411123750045974552631378173828125 : Int) * 102373207737425998703362462320732833256224619792030703521815480171089513122252230316481937536387647958313486712854461031440473482486685871) * (185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192 : Int) = (-53594413655926649519783938155899370828274461433865301680047615223758016032768690310720470655766638418327151318389203690643507769065283961345530459625421548456775 : Int) * 102373207737425998703362462320732833256224619792030703521815480171089513122252230316481937536387647958313486712854461031440473482486685871 * 2407501858168801069081144546705428017752472570823019037428729389566868666586667998649167010191071832837573181446640581814095446915046205596771288775090551914496 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P03LogY) * q11EdgeS003G035082P03LogP6) / ((1 : Rat) - (q11EdgeS003G035082P03LogY ^ 2))))) = N3.frac (-53594413655926649519783938155899370828274461433865301680047615223758016032768690310720470655766638418327151318389203690643507769065283961345530459625421548456775) (185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823457562451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-53594413655926649519783938155899370828274461433865301680047615223758016032768690310720470655766638418327151318389203690643507769065283961345530459625421548456775 : Int) * 823457562451 + (1 : Int) * 185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192) * (185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192 : Int) = (-53594413655701528455223882440238017775652852585691781843663970452914332443709430947623568932081595396762479442314033081108818257161159411519976260804879967750983 : Int) * 185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192 * 823457562451 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P03LogY) * q11EdgeS003G035082P03LogP6) / ((1 : Rat) - (q11EdgeS003G035082P03LogY ^ 2))))) + ((q11EdgeS003G035082P03LogUp - q11EdgeS003G035082P03LogDown) / q11EdgeS003G035082P03LogDown)) = N3.frac (-53594413655701528455223882440238017775652852585691781843663970452914332443709430947623568932081595396762479442314033081108818257161159411519976260804879967750983) (185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G035082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (88394948520182458076118531273039797481031602837263329449659425257038539565645902584069185154300942959066932187743818664400744158009795108295149438706384896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-53594413655701528455223882440238017775652852585691781843663970452914332443709430947623568932081595396762479442314033081108818257161159411519976260804879967750983 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192) * (88394948520182458076118531273039797481031602837263329449659425257038539565645902584069185154300942959066932187743818664400744158009795108295149438706384896000000000000000000000 : Int) = (96985610781864488803443606681798146923379140496713040724223197407985027664862919139786850095497217831897368948505693529564006468677975051337657646319386684834476363610111079181 : Int) * 185377643078997682319248130096317957366940387953372465882012162996648887327173435895985859784712531128493134971391324799685349412458557830951389235681972497416192 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P03LogY) * q11EdgeS003G035082P03LogP6) / ((1 : Rat) - (q11EdgeS003G035082P03LogY ^ 2))))) + ((q11EdgeS003G035082P03LogUp - q11EdgeS003G035082P03LogDown) / q11EdgeS003G035082P03LogDown)) + ((q11EdgeS003G035082P03LogK : Rat) * L2.hi)) = N3.frac (96985610781864488803443606681798146923379140496713040724223197407985027664862919139786850095497217831897368948505693529564006468677975051337657646319386684834476363610111079181) (88394948520182458076118531273039797481031602837263329449659425257038539565645902584069185154300942959066932187743818664400744158009795108295149438706384896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (88394948520182458076118531273039797481031602837263329449659425257038539565645902584069185154300942959066932187743818664400744158009795108295149438706384896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1206367655192 : Int) * 88394948520182458076118531273039797481031602837263329449659425257038539565645902584069185154300942959066932187743818664400744158009795108295149438706384896000000000000000000000 ≤ (96985610777786921320517317942306773271858910133024269678636089156588539813721149215097290126943959344299454356762270543291220058746809019259388640125416259276889322484163153139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24005046707679652627507923201116841732038337638126149783363495867158935943009673186561143536941666678917875150654349483557461249317400635443027280544659630356024489022653988864 rfl
  have hInt115 : (96985610777786921320517317942306773271858910133024269678636089156588539813721149215097290126943959344299454356762270543291220058746809019259388640125416259276889322484163153139 : Int) * 1099511627776 < ((1206367655192 : Int)+1) * 88394948520182458076118531273039797481031602837263329449659425257038539565645902584069185154300942959066932187743818664400744158009795108295149438706384896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64389901812502805448610608071922955748993265199137179666295929389879603622636229397508041617359276280149057037089469180843282908692394472852122158161725265643975510977346011135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P03LogY) * q11EdgeS003G035082P03LogP6) / ((1 : Rat) - (q11EdgeS003G035082P03LogY ^ 2))))) + ((q11EdgeS003G035082P03LogK : Rat) * L2.lo))) = N3.frac (1206367655192) 1099511627776 := root129_rdn_cert (1206367655192 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (88394948520182458076118531273039797481031602837263329449659425257038539565645902584069185154300942959066932187743818664400744158009795108295149438706384896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1206367655243 : Int)-1) * 88394948520182458076118531273039797481031602837263329449659425257038539565645902584069185154300942959066932187743818664400744158009795108295149438706384896000000000000000000000 < (96985610781864488803443606681798146923379140496713040724223197407985027664862919139786850095497217831897368948505693529564006468677975051337657646319386684834476363610111079181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87590481217327568602320817442372431854399331961418572394065615393527787701813556480262497269565499676404763142349705018107829392924232457427804346451374845550484482473334931455 rfl
  have hInt119 : (96985610781864488803443606681798146923379140496713040724223197407985027664862919139786850095497217831897368948505693529564006468677975051337657646319386684834476363610111079181 : Int) * 1099511627776 ≤ (1206367655243 : Int) * 88394948520182458076118531273039797481031602837263329449659425257038539565645902584069185154300942959066932187743818664400744158009795108295149438706384896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 804467302854889473797713830667365626632270875844757055593809863510751863832346103806687884735443282662169045394113646292914765085562650867345092255010050449515517526665068544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P03LogY) * q11EdgeS003G035082P03LogP6) / ((1 : Rat) - (q11EdgeS003G035082P03LogY ^ 2))))) + ((q11EdgeS003G035082P03LogUp - q11EdgeS003G035082P03LogDown) / q11EdgeS003G035082P03LogDown)) + ((q11EdgeS003G035082P03LogK : Rat) * L2.hi))) = N3.frac (1206367655243) 1099511627776 := root129_rup_cert (1206367655243 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G035082P03LogPositive.lo = N3.frac (150795956899) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G035082P03LogPositive.hi = N3.frac (1206367655243) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1206367655192 : Int) * 137438953472 = (150795956899 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P03LogY) * q11EdgeS003G035082P03LogP6) / ((1 : Rat) - (q11EdgeS003G035082P03LogY ^ 2))))) + ((q11EdgeS003G035082P03LogK : Rat) * L2.lo))) = q11EdgeS003G035082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1206367655243 : Int) * 1099511627776 = (1206367655243 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G035082P03LogY * q11EdgeS003G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P03LogY) * q11EdgeS003G035082P03LogP6) / ((1 : Rat) - (q11EdgeS003G035082P03LogY ^ 2))))) + ((q11EdgeS003G035082P03LogUp - q11EdgeS003G035082P03LogDown) / q11EdgeS003G035082P03LogDown)) + ((q11EdgeS003G035082P03LogK : Rat) * L2.hi))) = q11EdgeS003G035082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G035082P03LogValue : QI := ⟨((150795956899 : Rat) / 137438953472), ((1206367655243 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G035082P03LogValue_exact : logI q11EdgeS003G035082P03LogArgument = q11EdgeS003G035082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082P03LogArgument q11EdgeS003G035082P03LogK q11EdgeS003G035082P03LogPositive q11EdgeS003G035082P03LogValue q11EdgeS003G035082P03LogK_exact q11EdgeS003G035082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P03LogArgument = N3.frac (5150675433794609702716471590216187481524161) (1719344076911258324304535212684864376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1719344076911258324304535212684864376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1719344076911258324304535212684864376562499 rfl
  have hInt7 : (0 : Int) * 1719344076911258324304535212684864376562500 < (5150675433794609702716471590216187481524161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5150675433794609702716471590216187481524160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P03LogPositive.lo = N3.frac (150795956899) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G035082P03LogPositive.hi = N3.frac (1206367655243) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G035082P03LogValue.lo = N3.frac (150795956899) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G035082P03LogValue.hi = N3.frac (1206367655243) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (150795956899 : Int) * 137438953472 = (150795956899 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G035082P03LogPositive.lo = q11EdgeS003G035082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1206367655243 : Int) * 1099511627776 = (1206367655243 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G035082P03LogPositive.hi = q11EdgeS003G035082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082P03AtanMagnitude : Rat := ((726426200883043357877 : Rat) / 211192436162500000000)
def q11EdgeS003G035082P03AtanReduced : Rat := ((211192436162500000000 : Rat) / 726426200883043357877)
def q11EdgeS003G035082P03AtanRatio : Rat := ((118343543766956642123 : Rat) / 3116897239694673431508)
def q11EdgeS003G035082P03AtanDown : Rat := ((41746677043 : Rat) / 1099511627776)
def q11EdgeS003G035082P03AtanUp : Rat := ((10436669261 : Rat) / 274877906944)
def q11EdgeS003G035082P03AtanIndex : Nat := 1
theorem q11EdgeS003G035082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082P03AtanArgument = q11EdgeS003G035082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082P03AtanArgument = N3.frac (726426200883043357877) (211192436162500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (211192436162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211192436162499999999 rfl
  have hInt5 : (0 : Int) * 211192436162500000000 ≤ (726426200883043357877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 726426200883043357877 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082P03AtanMagnitude = N3.frac (726426200883043357877) (211192436162500000000) := rfl
  have hInt8 : (211192436162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (211192436162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (726426200883043357877 : Int) * 211192436162500000000 = (726426200883043357877 : Int) * 211192436162500000000 := rfl
  have hBridge11 : q11EdgeS003G035082P03AtanArgument = q11EdgeS003G035082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082P03AtanMagnitude = q11EdgeS003G035082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G035082P03AtanMagnitude = N3.frac (726426200883043357877) (211192436162500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (211192436162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211192436162499999999 rfl
  have hInt5 : (1 : Int) * 211192436162500000000 < (726426200883043357877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515233764720543357876 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (211192436162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (726426200883043357877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (726426200883043357877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 211192436162500000000 * (726426200883043357877 : Int) = (211192436162500000000 : Int) * 1 * (726426200883043357877 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082P03AtanMagnitude) = N3.frac (211192436162500000000) (726426200883043357877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082P03AtanReduced = N3.frac (211192436162500000000) (726426200883043357877) := rfl
  have hInt14 : (726426200883043357877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (726426200883043357877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (211192436162500000000 : Int) * 726426200883043357877 = (211192436162500000000 : Int) * 726426200883043357877 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082P03AtanMagnitude) = q11EdgeS003G035082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082P03AtanIndex_exact : atIdx q11EdgeS003G035082P03AtanReduced = q11EdgeS003G035082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G035082P03AtanReduced = N3.frac (211192436162500000000) (726426200883043357877) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (726426200883043357877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 726426200883043357876 rfl
  have hInt12 : (1 : Int) * 726426200883043357877 ≤ (211192436162500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 963113288416956642123 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (726426200883043357877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 726426200883043357876 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (211192436162500000000 : Int) * 8 < (3 : Int) * 726426200883043357877 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489739113349130073630 rfl
  have hBridge25 : q11EdgeS003G035082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G035082P03AtanIndex]
theorem q11EdgeS003G035082P03AtanRatio_exact : (q11EdgeS003G035082P03AtanReduced - (q11EdgeS003G035082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082P03AtanReduced * ((q11EdgeS003G035082P03AtanIndex : Rat) / 4)) = q11EdgeS003G035082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G035082P03AtanReduced = N3.frac (211192436162500000000) (726426200883043357877) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G035082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G035082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G035082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (726426200883043357877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2905704803532173431508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((211192436162500000000 : Int) * 4 - (1 : Int) * 726426200883043357877) * (2905704803532173431508 : Int) = (118343543766956642123 : Int) * 726426200883043357877 * 4 := rfl
  have hBridge16 : (q11EdgeS003G035082P03AtanReduced - ((q11EdgeS003G035082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (118343543766956642123) (2905704803532173431508) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (726426200883043357877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (726426200883043357877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211192436162500000000 : Int) * (1 : Int) * (726426200883043357877 : Int) = (52798109040625000000 : Int) * 726426200883043357877 * 4 := rfl
  have hBridge22 : (q11EdgeS003G035082P03AtanReduced * ((q11EdgeS003G035082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (52798109040625000000) (726426200883043357877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (726426200883043357877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (726426200883043357877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 726426200883043357877 + (52798109040625000000 : Int) * 1) * (726426200883043357877 : Int) = (779224309923668357877 : Int) * 1 * 726426200883043357877 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082P03AtanReduced * ((q11EdgeS003G035082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (779224309923668357877) (726426200883043357877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2905704803532173431508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (726426200883043357877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3116897239694673431508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (779224309923668357877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (118343543766956642123 : Int) * 726426200883043357877 * (3116897239694673431508 : Int) = (118343543766956642123 : Int) * 2905704803532173431508 * (779224309923668357877 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082P03AtanReduced - ((q11EdgeS003G035082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P03AtanReduced * ((q11EdgeS003G035082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (118343543766956642123) (3116897239694673431508) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082P03AtanRatio = N3.frac (118343543766956642123) (3116897239694673431508) := rfl
  have hInt35 : (3116897239694673431508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3116897239694673431508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (118343543766956642123 : Int) * 3116897239694673431508 = (118343543766956642123 : Int) * 3116897239694673431508 := rfl
  have hBridge38 : ((q11EdgeS003G035082P03AtanReduced - ((q11EdgeS003G035082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P03AtanReduced * ((q11EdgeS003G035082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082P03AtanDown_exact : rdn q11EdgeS003G035082P03AtanRatio = q11EdgeS003G035082P03AtanDown := by
  have hBridge1 : q11EdgeS003G035082P03AtanRatio = N3.frac (118343543766956642123) (3116897239694673431508) := rfl
  have hInt2 : 0 < (3116897239694673431508 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41746677043 : Int) * 3116897239694673431508 ≤ (118343543766956642123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2235104709757761937604 rfl
  have hInt4 : (118343543766956642123 : Int) * 1099511627776 < ((41746677043 : Int)+1) * 3116897239694673431508 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 881792529936911493903 rfl
  have hBridge5 : (rdn q11EdgeS003G035082P03AtanRatio) = N3.frac (41746677043) 1099511627776 := root129_rdn_cert (41746677043 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41746677043 : Int) * 1099511627776 = (41746677043 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082P03AtanRatio) = q11EdgeS003G035082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082P03AtanUp_exact : rup q11EdgeS003G035082P03AtanRatio = q11EdgeS003G035082P03AtanUp := by
  have hBridge1 : q11EdgeS003G035082P03AtanRatio = N3.frac (118343543766956642123) (3116897239694673431508) := rfl
  have hInt2 : 0 < (3116897239694673431508 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41746677044 : Int)-1) * 3116897239694673431508 < (118343543766956642123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2235104709757761937603 rfl
  have hInt4 : (118343543766956642123 : Int) * 1099511627776 ≤ (41746677044 : Int) * 3116897239694673431508 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 881792529936911493904 rfl
  have hBridge5 : (rup q11EdgeS003G035082P03AtanRatio) = N3.frac (41746677044) 1099511627776 := root129_rup_cert (41746677044 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P03AtanUp = N3.frac (10436669261) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41746677044 : Int) * 274877906944 = (10436669261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082P03AtanRatio) = q11EdgeS003G035082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082P03AtanH0 : Rat := ((8943199978660659557472449183179800210780977419897611223988836550274730367217912148221203015202704348802898414943982779538733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G035082P03AtanH1 : Rat := ((2464933311736634043320595667045613054207450550115573105555382273330486494765777893768935767143756443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G035082P03AtanH2 : Rat := ((1223165621712197531832504369428280008157890811626979319814273487822891541213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G035082P03AtanH3 : Rat := ((144526622312123588140514271376225671451256480427439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G035082P03AtanH4 : Rat := ((13282498950363728032753295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G035082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P03AtanP1 : Rat := ((1742785044132543223849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G035082P03AtanP2 : Rat := ((3037299710052070632432730334900286122374801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G035082P03AtanP3 : Rat := ((5293360509226858654801318157029820261608498305888315456419829049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G035082P03AtanP4 : Rat := ((9225189528682392333577608232163628345046929830704104243560604121967723161763919789601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G035082P03AtanP5 : Rat := ((16077522339875818745848915773400269647451949740402161496055563933407383745990192097514786785808766325394249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G035082P03AtanP6 : Rat := ((28019665480642428369951786396390886250034149615971753687511922946583341692647947551389982166495762617526893092385219118384244401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G035082P03AtanH6_exact : hsum (-q11EdgeS003G035082P03AtanDown ^ 2) 6 0 = q11EdgeS003G035082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41746677043 : Int) * (41746677043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1742785044132543223849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03AtanDown ^ 2) = (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) := pow_two q11EdgeS003G035082P03AtanDown
  have hBridge8 : (q11EdgeS003G035082P03AtanDown ^ 2) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P03AtanDown ^ 2)) = N3.frac (-1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082P03AtanH5_exact : hsum (-q11EdgeS003G035082P03AtanDown ^ 2) 5 1 = q11EdgeS003G035082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41746677043 : Int) * (41746677043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1742785044132543223849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03AtanDown ^ 2) = (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) := pow_two q11EdgeS003G035082P03AtanDown
  have hBridge8 : (q11EdgeS003G035082P03AtanDown ^ 2) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P03AtanDown ^ 2)) = N3.frac (-1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1742785044132543223849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH6)) = q11EdgeS003G035082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P03AtanDown ^ 2) 5 0 q11EdgeS003G035082P03AtanH6 q11EdgeS003G035082P03AtanH5 q11EdgeS003G035082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2c0f79fbd11ee729 : q11EdgeS003G035082P03AtanH4 = N3.frac (13282498950363728032753295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P03AtanH4_exact : hsum (-q11EdgeS003G035082P03AtanDown ^ 2) 4 2 = q11EdgeS003G035082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41746677043 : Int) * (41746677043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1742785044132543223849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03AtanDown ^ 2) = (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) := pow_two q11EdgeS003G035082P03AtanDown
  have hBridge8 : (q11EdgeS003G035082P03AtanDown ^ 2) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P03AtanDown ^ 2)) = N3.frac (-1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P03AtanH4 = N3.frac (13282498950363728032753295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c0f79fbd11ee729
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1742785044132543223849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1742785044132543223849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH5) = N3.frac (-1742785044132543223849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1742785044132543223849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282498950363728032753295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH5)) = N3.frac (13282498950363728032753295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282498950363728032753295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282498950363728032753295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH5)) = q11EdgeS003G035082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P03AtanDown ^ 2) 4 1 q11EdgeS003G035082P03AtanH5 q11EdgeS003G035082P03AtanH4 q11EdgeS003G035082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1a01484b39ce6790 : q11EdgeS003G035082P03AtanH3 = N3.frac (144526622312123588140514271376225671451256480427439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P03AtanH3_exact : hsum (-q11EdgeS003G035082P03AtanDown ^ 2) 3 3 = q11EdgeS003G035082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41746677043 : Int) * (41746677043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1742785044132543223849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03AtanDown ^ 2) = (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) := pow_two q11EdgeS003G035082P03AtanDown
  have hBridge8 : (q11EdgeS003G035082P03AtanDown ^ 2) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P03AtanDown ^ 2)) = N3.frac (-1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P03AtanH3 = N3.frac (144526622312123588140514271376225671451256480427439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a01484b39ce6790
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P03AtanH4 = N3.frac (13282498950363728032753295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c0f79fbd11ee729
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1742785044132543223849 : Int) * (13282498950363728032753295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-23148540519400108807218151812335356382977332455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH4) = N3.frac (-23148540519400108807218151812335356382977332455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-23148540519400108807218151812335356382977332455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144526622312123588140514271376225671451256480427439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH4)) = N3.frac (144526622312123588140514271376225671451256480427439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144526622312123588140514271376225671451256480427439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144526622312123588140514271376225671451256480427439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH4)) = q11EdgeS003G035082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P03AtanDown ^ 2) 3 2 q11EdgeS003G035082P03AtanH4 q11EdgeS003G035082P03AtanH3 q11EdgeS003G035082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_58d7a52c8122aa2a : q11EdgeS003G035082P03AtanH2 = N3.frac (1223165621712197531832504369428280008157890811626979319814273487822891541213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P03AtanH2_exact : hsum (-q11EdgeS003G035082P03AtanDown ^ 2) 2 4 = q11EdgeS003G035082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41746677043 : Int) * (41746677043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1742785044132543223849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03AtanDown ^ 2) = (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) := pow_two q11EdgeS003G035082P03AtanDown
  have hBridge8 : (q11EdgeS003G035082P03AtanDown ^ 2) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P03AtanDown ^ 2)) = N3.frac (-1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P03AtanH2 = N3.frac (1223165621712197531832504369428280008157890811626979319814273487822891541213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58d7a52c8122aa2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P03AtanH3 = N3.frac (144526622312123588140514271376225671451256480427439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a01484b39ce6790
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1742785044132543223849 : Int) * (144526622312123588140514271376225671451256480427439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-251878835844561713744159717312504662111105781564923632799921934578792711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH3) = N3.frac (-251878835844561713744159717312504662111105781564923632799921934578792711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-251878835844561713744159717312504662111105781564923632799921934578792711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223165621712197531832504369428280008157890811626979319814273487822891541213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH3)) = N3.frac (1223165621712197531832504369428280008157890811626979319814273487822891541213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223165621712197531832504369428280008157890811626979319814273487822891541213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223165621712197531832504369428280008157890811626979319814273487822891541213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH3)) = q11EdgeS003G035082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P03AtanDown ^ 2) 2 3 q11EdgeS003G035082P03AtanH3 q11EdgeS003G035082P03AtanH2 q11EdgeS003G035082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9c9aa528e7cbec77 : q11EdgeS003G035082P03AtanH1 = N3.frac (2464933311736634043320595667045613054207450550115573105555382273330486494765777893768935767143756443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P03AtanH1_exact : hsum (-q11EdgeS003G035082P03AtanDown ^ 2) 1 5 = q11EdgeS003G035082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41746677043 : Int) * (41746677043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1742785044132543223849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03AtanDown ^ 2) = (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) := pow_two q11EdgeS003G035082P03AtanDown
  have hBridge8 : (q11EdgeS003G035082P03AtanDown ^ 2) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P03AtanDown ^ 2)) = N3.frac (-1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P03AtanH1 = N3.frac (2464933311736634043320595667045613054207450550115573105555382273330486494765777893768935767143756443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c9aa528e7cbec77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P03AtanH2 = N3.frac (1223165621712197531832504369428280008157890811626979319814273487822891541213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58d7a52c8122aa2a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1742785044132543223849 : Int) * (1223165621712197531832504369428280008157890811626979319814273487822891541213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2131714752017101845654403580219638158673173206360843733450783704177288510861941507585443267988837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH2) = N3.frac (-2131714752017101845654403580219638158673173206360843733450783704177288510861941507585443267988837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2131714752017101845654403580219638158673173206360843733450783704177288510861941507585443267988837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464933311736634043320595667045613054207450550115573105555382273330486494765777893768935767143756443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH2)) = N3.frac (2464933311736634043320595667045613054207450550115573105555382273330486494765777893768935767143756443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464933311736634043320595667045613054207450550115573105555382273330486494765777893768935767143756443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464933311736634043320595667045613054207450550115573105555382273330486494765777893768935767143756443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH2)) = q11EdgeS003G035082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P03AtanDown ^ 2) 1 4 q11EdgeS003G035082P03AtanH2 q11EdgeS003G035082P03AtanH1 q11EdgeS003G035082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8f3c95010161ea38 : q11EdgeS003G035082P03AtanH0 = N3.frac (8943199978660659557472449183179800210780977419897611223988836550274730367217912148221203015202704348802898414943982779538733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P03AtanH0_exact : hsum (-q11EdgeS003G035082P03AtanDown ^ 2) 0 6 = q11EdgeS003G035082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41746677043 : Int) * (41746677043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1742785044132543223849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P03AtanDown ^ 2) = (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) := pow_two q11EdgeS003G035082P03AtanDown
  have hBridge8 : (q11EdgeS003G035082P03AtanDown ^ 2) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P03AtanDown ^ 2)) = N3.frac (-1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P03AtanH0 = N3.frac (8943199978660659557472449183179800210780977419897611223988836550274730367217912148221203015202704348802898414943982779538733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f3c95010161ea38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P03AtanH1 = N3.frac (2464933311736634043320595667045613054207450550115573105555382273330486494765777893768935767143756443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c9aa528e7cbec77
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1742785044132543223849 : Int) * (2464933311736634043320595667045613054207450550115573105555382273330486494765777893768935767143756443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4295848910478705685310747810635933771453152255648247969398120138613643070442591170518133912973237122506075941587285009107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH1) = N3.frac (-4295848910478705685310747810635933771453152255648247969398120138613643070442591170518133912973237122506075941587285009107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4295848910478705685310747810635933771453152255648247969398120138613643070442591170518133912973237122506075941587285009107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943199978660659557472449183179800210780977419897611223988836550274730367217912148221203015202704348802898414943982779538733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH1)) = N3.frac (8943199978660659557472449183179800210780977419897611223988836550274730367217912148221203015202704348802898414943982779538733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943199978660659557472449183179800210780977419897611223988836550274730367217912148221203015202704348802898414943982779538733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943199978660659557472449183179800210780977419897611223988836550274730367217912148221203015202704348802898414943982779538733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P03AtanDown ^ 2)) * q11EdgeS003G035082P03AtanH1)) = q11EdgeS003G035082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P03AtanDown ^ 2) 0 5 q11EdgeS003G035082P03AtanH1 q11EdgeS003G035082P03AtanH0 q11EdgeS003G035082P03AtanH1_exact hBridge33
theorem q11EdgeS003G035082P03AtanP0_exact : (q11EdgeS003G035082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G035082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a513a9d00fbedacf : q11EdgeS003G035082P03AtanP1 = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P03AtanP1_exact : (q11EdgeS003G035082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G035082P03AtanP1 = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a513a9d00fbedacf
  have hBridge2 : q11EdgeS003G035082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41746677043 : Int) * (41746677043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1742785044132543223849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P03AtanDown ^ 2) = (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) := pow_two q11EdgeS003G035082P03AtanDown
  have hBridge10 : (q11EdgeS003G035082P03AtanDown ^ 2) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1742785044132543223849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1742785044132543223849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P03AtanP0 * (q11EdgeS003G035082P03AtanDown ^ 2)) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1742785044132543223849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1742785044132543223849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P03AtanP0 * (q11EdgeS003G035082P03AtanDown ^ 2)) = q11EdgeS003G035082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P03AtanDown ^ 2) 0 q11EdgeS003G035082P03AtanP0 q11EdgeS003G035082P03AtanP1 q11EdgeS003G035082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_89a6e1a2efa0cd3d : q11EdgeS003G035082P03AtanP2 = N3.frac (3037299710052070632432730334900286122374801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P03AtanP2_exact : (q11EdgeS003G035082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G035082P03AtanP2 = N3.frac (3037299710052070632432730334900286122374801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_89a6e1a2efa0cd3d
  have hBridge2 : q11EdgeS003G035082P03AtanP1 = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a513a9d00fbedacf
  have hBridge3 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41746677043 : Int) * (41746677043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1742785044132543223849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P03AtanDown ^ 2) = (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) := pow_two q11EdgeS003G035082P03AtanDown
  have hBridge10 : (q11EdgeS003G035082P03AtanDown ^ 2) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1742785044132543223849 : Int) * (1742785044132543223849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3037299710052070632432730334900286122374801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P03AtanP1 * (q11EdgeS003G035082P03AtanDown ^ 2)) = N3.frac (3037299710052070632432730334900286122374801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3037299710052070632432730334900286122374801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3037299710052070632432730334900286122374801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P03AtanP1 * (q11EdgeS003G035082P03AtanDown ^ 2)) = q11EdgeS003G035082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P03AtanDown ^ 2) 1 q11EdgeS003G035082P03AtanP1 q11EdgeS003G035082P03AtanP2 q11EdgeS003G035082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bab2538f7e305843 : q11EdgeS003G035082P03AtanP3 = N3.frac (5293360509226858654801318157029820261608498305888315456419829049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P03AtanP3_exact : (q11EdgeS003G035082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G035082P03AtanP3 = N3.frac (5293360509226858654801318157029820261608498305888315456419829049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bab2538f7e305843
  have hBridge2 : q11EdgeS003G035082P03AtanP2 = N3.frac (3037299710052070632432730334900286122374801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_89a6e1a2efa0cd3d
  have hBridge3 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41746677043 : Int) * (41746677043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1742785044132543223849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P03AtanDown ^ 2) = (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) := pow_two q11EdgeS003G035082P03AtanDown
  have hBridge10 : (q11EdgeS003G035082P03AtanDown ^ 2) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3037299710052070632432730334900286122374801 : Int) * (1742785044132543223849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5293360509226858654801318157029820261608498305888315456419829049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P03AtanP2 * (q11EdgeS003G035082P03AtanDown ^ 2)) = N3.frac (5293360509226858654801318157029820261608498305888315456419829049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5293360509226858654801318157029820261608498305888315456419829049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5293360509226858654801318157029820261608498305888315456419829049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P03AtanP2 * (q11EdgeS003G035082P03AtanDown ^ 2)) = q11EdgeS003G035082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P03AtanDown ^ 2) 2 q11EdgeS003G035082P03AtanP2 q11EdgeS003G035082P03AtanP3 q11EdgeS003G035082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f0ff94e9631a4f29 : q11EdgeS003G035082P03AtanP4 = N3.frac (9225189528682392333577608232163628345046929830704104243560604121967723161763919789601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P03AtanP4_exact : (q11EdgeS003G035082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G035082P03AtanP4 = N3.frac (9225189528682392333577608232163628345046929830704104243560604121967723161763919789601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0ff94e9631a4f29
  have hBridge2 : q11EdgeS003G035082P03AtanP3 = N3.frac (5293360509226858654801318157029820261608498305888315456419829049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bab2538f7e305843
  have hBridge3 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41746677043 : Int) * (41746677043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1742785044132543223849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P03AtanDown ^ 2) = (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) := pow_two q11EdgeS003G035082P03AtanDown
  have hBridge10 : (q11EdgeS003G035082P03AtanDown ^ 2) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5293360509226858654801318157029820261608498305888315456419829049 : Int) * (1742785044132543223849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9225189528682392333577608232163628345046929830704104243560604121967723161763919789601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P03AtanP3 * (q11EdgeS003G035082P03AtanDown ^ 2)) = N3.frac (9225189528682392333577608232163628345046929830704104243560604121967723161763919789601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9225189528682392333577608232163628345046929830704104243560604121967723161763919789601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9225189528682392333577608232163628345046929830704104243560604121967723161763919789601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P03AtanP3 * (q11EdgeS003G035082P03AtanDown ^ 2)) = q11EdgeS003G035082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P03AtanDown ^ 2) 3 q11EdgeS003G035082P03AtanP3 q11EdgeS003G035082P03AtanP4 q11EdgeS003G035082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_19faeeef64be067f : q11EdgeS003G035082P03AtanP5 = N3.frac (16077522339875818745848915773400269647451949740402161496055563933407383745990192097514786785808766325394249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P03AtanP5_exact : (q11EdgeS003G035082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G035082P03AtanP5 = N3.frac (16077522339875818745848915773400269647451949740402161496055563933407383745990192097514786785808766325394249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_19faeeef64be067f
  have hBridge2 : q11EdgeS003G035082P03AtanP4 = N3.frac (9225189528682392333577608232163628345046929830704104243560604121967723161763919789601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0ff94e9631a4f29
  have hBridge3 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41746677043 : Int) * (41746677043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1742785044132543223849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P03AtanDown ^ 2) = (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) := pow_two q11EdgeS003G035082P03AtanDown
  have hBridge10 : (q11EdgeS003G035082P03AtanDown ^ 2) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9225189528682392333577608232163628345046929830704104243560604121967723161763919789601 : Int) * (1742785044132543223849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (16077522339875818745848915773400269647451949740402161496055563933407383745990192097514786785808766325394249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P03AtanP4 * (q11EdgeS003G035082P03AtanDown ^ 2)) = N3.frac (16077522339875818745848915773400269647451949740402161496055563933407383745990192097514786785808766325394249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16077522339875818745848915773400269647451949740402161496055563933407383745990192097514786785808766325394249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (16077522339875818745848915773400269647451949740402161496055563933407383745990192097514786785808766325394249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P03AtanP4 * (q11EdgeS003G035082P03AtanDown ^ 2)) = q11EdgeS003G035082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P03AtanDown ^ 2) 4 q11EdgeS003G035082P03AtanP4 q11EdgeS003G035082P03AtanP5 q11EdgeS003G035082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eb23857ce65c3ac6 : q11EdgeS003G035082P03AtanP6 = N3.frac (28019665480642428369951786396390886250034149615971753687511922946583341692647947551389982166495762617526893092385219118384244401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P03AtanP6_exact : (q11EdgeS003G035082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G035082P03AtanP6 = N3.frac (28019665480642428369951786396390886250034149615971753687511922946583341692647947551389982166495762617526893092385219118384244401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eb23857ce65c3ac6
  have hBridge2 : q11EdgeS003G035082P03AtanP5 = N3.frac (16077522339875818745848915773400269647451949740402161496055563933407383745990192097514786785808766325394249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_19faeeef64be067f
  have hBridge3 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41746677043 : Int) * (41746677043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1742785044132543223849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P03AtanDown ^ 2) = (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanDown) := pow_two q11EdgeS003G035082P03AtanDown
  have hBridge10 : (q11EdgeS003G035082P03AtanDown ^ 2) = N3.frac (1742785044132543223849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16077522339875818745848915773400269647451949740402161496055563933407383745990192097514786785808766325394249 : Int) * (1742785044132543223849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28019665480642428369951786396390886250034149615971753687511922946583341692647947551389982166495762617526893092385219118384244401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P03AtanP5 * (q11EdgeS003G035082P03AtanDown ^ 2)) = N3.frac (28019665480642428369951786396390886250034149615971753687511922946583341692647947551389982166495762617526893092385219118384244401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28019665480642428369951786396390886250034149615971753687511922946583341692647947551389982166495762617526893092385219118384244401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28019665480642428369951786396390886250034149615971753687511922946583341692647947551389982166495762617526893092385219118384244401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P03AtanP5 * (q11EdgeS003G035082P03AtanDown ^ 2)) = q11EdgeS003G035082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P03AtanDown ^ 2) 5 q11EdgeS003G035082P03AtanP5 q11EdgeS003G035082P03AtanP6 q11EdgeS003G035082P03AtanP5_exact hBridge19
def q11EdgeS003G035082P03AtanSeries : QI := ⟨((5867564329320279256620433084079613741017359791190804984127597837700808323970946378860838723665911082425203355069377472512768431758426168133275776027134747165477 : Rat) / (45045 * 2 ^ 520)), ((5867564329460898428175631479057992327726205361978634773310205655943327910531400053813980908096197749935732353474352311786812826541055226415844625306483532807387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G035082P03AtanShifted : QI := ⟨((4171781986485921382555009693620216812943977712958936122805680580173434722103383797395618467611867483148854401019826535172656236805053722426739413177741311514392542047895472149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4171781986499331871815151372008713393193783668109774130413570664567648854290905472645877388007378546188480493684408793368819100262662738228441055140631557129631437188006754283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G035082P03AtanPositive : QI := ⟨((18989590991961165058157817255856685063735649145822152427474211662104968299893796179962728559692508805298196332313444301041410115197069357178662716837983387013853482544139257877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18989590991974575547491683874211522499252827165919790036987901066981187358802455285050932653517544151000180875632436735617003823997941344679669454461428336394135969446882260971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G035082P03AtanValue : QI := ⟨((708012651889 : Rat) / 549755813888), ((354006325945 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d2eae5018ea4bdd9 : q11EdgeS003G035082P03AtanSeries.lo = N3.frac (5867564329320279256620433084079613741017359791190804984127597837700808323970946378860838723665911082425203355069377472512768431758426168133275776027134747165477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_385ecb3bbf54e1f1 : q11EdgeS003G035082P03AtanSeries.hi = N3.frac (5867564329460898428175631479057992327726205361978634773310205655943327910531400053813980908096197749935732353474352311786812826541055226415844625306483532807387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P03AtanSeries_exact : atser q11EdgeS003G035082P03AtanRatio = q11EdgeS003G035082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082P03AtanRatio q11EdgeS003G035082P03AtanDown q11EdgeS003G035082P03AtanUp q11EdgeS003G035082P03AtanH0 q11EdgeS003G035082P03AtanP6 q11EdgeS003G035082P03AtanSeries
    q11EdgeS003G035082P03AtanDown_exact q11EdgeS003G035082P03AtanUp_exact q11EdgeS003G035082P03AtanH0_exact q11EdgeS003G035082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P03AtanDown = N3.frac (41746677043) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082P03AtanUp = N3.frac (10436669261) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G035082P03AtanH0 = N3.frac (8943199978660659557472449183179800210780977419897611223988836550274730367217912148221203015202704348802898414943982779538733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f3c95010161ea38
  have hBridge7 : q11EdgeS003G035082P03AtanP6 = N3.frac (28019665480642428369951786396390886250034149615971753687511922946583341692647947551389982166495762617526893092385219118384244401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eb23857ce65c3ac6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (41746677043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41746677043 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G035082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (41746677043 : Int) * (8943199978660659557472449183179800210780977419897611223988836550274730367217912148221203015202704348802898414943982779538733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (373348881240111046235173633420436267200736791156340977895033893701633401564150972856536909200605117629686223791003054033556955060406519 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanH0) = N3.frac (373348881240111046235173633420436267200736791156340977895033893701633401564150972856536909200605117629686223791003054033556955060406519) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41746677043 : Int) * (28019665480642428369951786396390886250034149615971753687511922946583341692647947551389982166495762617526893092385219118384244401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1169727925673274825323638152171051109068724991739115275802904589462915705926690833924680231250228057021887537294993305081976234988127986243 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanP6) = N3.frac (1169727925673274825323638152171051109068724991739115275802904589462915705926690833924680231250228057021887537294993305081976234988127986243) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1169727925673274825323638152171051109068724991739115275802904589462915705926690833924680231250228057021887537294993305081976234988127986243 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1169727925673274825323638152171051109068724991739115275802904589462915705926690833924680231250228057021887537294993305081976234988127986243 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanP6) / (13 : Rat)) = N3.frac (1169727925673274825323638152171051109068724991739115275802904589462915705926690833924680231250228057021887537294993305081976234988127986243) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((373348881240111046235173633420436267200736791156340977895033893701633401564150972856536909200605117629686223791003054033556955060406519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1169727925673274825323638152171051109068724991739115275802904589462915705926690833924680231250228057021887537294993305081976234988127986243 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5867564329320279256620433084079613741017359791190804984127597837700808323970946378860838723665911082425203355069377472512768431758426168133275776027134747165477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanH0) - ((q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanP6) / (13 : Rat))) = N3.frac (5867564329320279256620433084079613741017359791190804984127597837700808323970946378860838723665911082425203355069377472512768431758426168133275776027134747165477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((373348881240111046235173633420436267200736791156340977895033893701633401564150972856536909200605117629686223791003054033556955060406519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1169727925673274825323638152171051109068724991739115275802904589462915705926690833924680231250228057021887537294993305081976234988127986243 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5867564329320279264726647608995408280510172185736189169973862030452877185285075183838844565737878561523237357633457907674449065212729772351371084494861691829467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanH0) + ((q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanP6) / (13 : Rat))) = N3.frac (5867564329320279264726647608995408280510172185736189169973862030452877185285075183838844565737878561523237357633457907674449065212729772351371084494861691829467) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10436669261 : Int) * 1099511627776 - (41746677043 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G035082P03AtanUp - q11EdgeS003G035082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5867564329320279264726647608995408280510172185736189169973862030452877185285075183838844565737878561523237357633457907674449065212729772351371084494861691829467 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5867564329460898428175631479057992327726205361978634773310205655943327910531400053813980908096197749935732353474352311786812826541055226415844625306483532807387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanH0) + ((q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P03AtanUp - q11EdgeS003G035082P03AtanDown)) = N3.frac (5867564329460898428175631479057992327726205361978634773310205655943327910531400053813980908096197749935732353474352311786812826541055226415844625306483532807387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G035082P03AtanSeries.lo = N3.frac (5867564329320279256620433084079613741017359791190804984127597837700808323970946378860838723665911082425203355069377472512768431758426168133275776027134747165477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2eae5018ea4bdd9
  have hBridge52 : q11EdgeS003G035082P03AtanSeries.hi = N3.frac (5867564329460898428175631479057992327726205361978634773310205655943327910531400053813980908096197749935732353474352311786812826541055226415844625306483532807387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_385ecb3bbf54e1f1
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5867564329320279256620433084079613741017359791190804984127597837700808323970946378860838723665911082425203355069377472512768431758426168133275776027134747165477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5867564329320279256620433084079613741017359791190804984127597837700808323970946378860838723665911082425203355069377472512768431758426168133275776027134747165477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanH0) - ((q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanP6) / (13 : Rat))) = q11EdgeS003G035082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5867564329460898428175631479057992327726205361978634773310205655943327910531400053813980908096197749935732353474352311786812826541055226415844625306483532807387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5867564329460898428175631479057992327726205361978634773310205655943327910531400053813980908096197749935732353474352311786812826541055226415844625306483532807387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanH0) + ((q11EdgeS003G035082P03AtanDown * q11EdgeS003G035082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P03AtanUp - q11EdgeS003G035082P03AtanDown)) = q11EdgeS003G035082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fbdcf5cca86eca3c : q11EdgeS003G035082P03AtanShifted.lo = N3.frac (4171781986485921382555009693620216812943977712958936122805680580173434722103383797395618467611867483148854401019826535172656236805053722426739413177741311514392542047895472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bdc02137d1bfd5f : q11EdgeS003G035082P03AtanShifted.hi = N3.frac (4171781986499331871815151372008713393193783668109774130413570664567648854290905472645877388007378546188480493684408793368819100262662738228441055140631557129631437188006754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P03AtanShifted_exact : atanS q11EdgeS003G035082P03AtanReduced = q11EdgeS003G035082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082P03AtanReduced q11EdgeS003G035082P03AtanRatio q11EdgeS003G035082P03AtanIndex q11EdgeS003G035082P03AtanSeries q11EdgeS003G035082P03AtanShifted
    q11EdgeS003G035082P03AtanIndex_exact q11EdgeS003G035082P03AtanRatio_exact q11EdgeS003G035082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G035082P03AtanSeries.lo = N3.frac (5867564329320279256620433084079613741017359791190804984127597837700808323970946378860838723665911082425203355069377472512768431758426168133275776027134747165477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2eae5018ea4bdd9
  have hBridge9 : q11EdgeS003G035082P03AtanSeries.hi = N3.frac (5867564329460898428175631479057992327726205361978634773310205655943327910531400053813980908096197749935732353474352311786812826541055226415844625306483532807387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_385ecb3bbf54e1f1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5867564329320279256620433084079613741017359791190804984127597837700808323970946378860838723665911082425203355069377472512768431758426168133275776027134747165477 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4171781986485921382555009693620216812943977712958936122805680580173434722103383797395618467611867483148854401019826535172656236805053722426739413177741311514392542047895472149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G035082P03AtanSeries.lo) = N3.frac (4171781986485921382555009693620216812943977712958936122805680580173434722103383797395618467611867483148854401019826535172656236805053722426739413177741311514392542047895472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5867564329460898428175631479057992327726205361978634773310205655943327910531400053813980908096197749935732353474352311786812826541055226415844625306483532807387 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4171781986499331871815151372008713393193783668109774130413570664567648854290905472645877388007378546188480493684408793368819100262662738228441055140631557129631437188006754283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G035082P03AtanSeries.hi) = N3.frac (4171781986499331871815151372008713393193783668109774130413570664567648854290905472645877388007378546188480493684408793368819100262662738228441055140631557129631437188006754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G035082P03AtanShifted.lo = N3.frac (4171781986485921382555009693620216812943977712958936122805680580173434722103383797395618467611867483148854401019826535172656236805053722426739413177741311514392542047895472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbdcf5cca86eca3c
  have hBridge21 : q11EdgeS003G035082P03AtanShifted.hi = N3.frac (4171781986499331871815151372008713393193783668109774130413570664567648854290905472645877388007378546188480493684408793368819100262662738228441055140631557129631437188006754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bdc02137d1bfd5f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4171781986485921382555009693620216812943977712958936122805680580173434722103383797395618467611867483148854401019826535172656236805053722426739413177741311514392542047895472149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4171781986485921382555009693620216812943977712958936122805680580173434722103383797395618467611867483148854401019826535172656236805053722426739413177741311514392542047895472149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G035082P03AtanSeries.lo) = q11EdgeS003G035082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4171781986499331871815151372008713393193783668109774130413570664567648854290905472645877388007378546188480493684408793368819100262662738228441055140631557129631437188006754283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4171781986499331871815151372008713393193783668109774130413570664567648854290905472645877388007378546188480493684408793368819100262662738228441055140631557129631437188006754283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G035082P03AtanSeries.hi) = q11EdgeS003G035082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G035082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_46e193209ad4a693 : q11EdgeS003G035082P03AtanPositive.lo = N3.frac (18989590991961165058157817255856685063735649145822152427474211662104968299893796179962728559692508805298196332313444301041410115197069357178662716837983387013853482544139257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7163c7cba77fe45 : q11EdgeS003G035082P03AtanPositive.hi = N3.frac (18989590991974575547491683874211522499252827165919790036987901066981187358802455285050932653517544151000180875632436735617003823997941344679669454461428336394135969446882260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P03AtanPositive_exact : atanP q11EdgeS003G035082P03AtanMagnitude = q11EdgeS003G035082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082P03AtanMagnitude q11EdgeS003G035082P03AtanReduced q11EdgeS003G035082P03AtanShifted q11EdgeS003G035082P03AtanPositive
    q11EdgeS003G035082P03AtanReduced_exact q11EdgeS003G035082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P03AtanMagnitude = N3.frac (726426200883043357877) (211192436162500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (211192436162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211192436162499999999 rfl
  have hInt7 : (1 : Int) * 211192436162500000000 < (726426200883043357877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515233764720543357876 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082P03AtanShifted.lo = N3.frac (4171781986485921382555009693620216812943977712958936122805680580173434722103383797395618467611867483148854401019826535172656236805053722426739413177741311514392542047895472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbdcf5cca86eca3c
  have hBridge24 : q11EdgeS003G035082P03AtanShifted.hi = N3.frac (4171781986499331871815151372008713393193783668109774130413570664567648854290905472645877388007378546188480493684408793368819100262662738228441055140631557129631437188006754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bdc02137d1bfd5f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4171781986499331871815151372008713393193783668109774130413570664567648854290905472645877388007378546188480493684408793368819100262662738228441055140631557129631437188006754283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18989590991961165058157817255856685063735649145822152427474211662104968299893796179962728559692508805298196332313444301041410115197069357178662716837983387013853482544139257877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P03AtanShifted.hi) = N3.frac (18989590991961165058157817255856685063735649145822152427474211662104968299893796179962728559692508805298196332313444301041410115197069357178662716837983387013853482544139257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4171781986485921382555009693620216812943977712958936122805680580173434722103383797395618467611867483148854401019826535172656236805053722426739413177741311514392542047895472149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18989590991974575547491683874211522499252827165919790036987901066981187358802455285050932653517544151000180875632436735617003823997941344679669454461428336394135969446882260971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P03AtanShifted.lo) = N3.frac (18989590991974575547491683874211522499252827165919790036987901066981187358802455285050932653517544151000180875632436735617003823997941344679669454461428336394135969446882260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082P03AtanPositive.lo = N3.frac (18989590991961165058157817255856685063735649145822152427474211662104968299893796179962728559692508805298196332313444301041410115197069357178662716837983387013853482544139257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46e193209ad4a693
  have hBridge46 : q11EdgeS003G035082P03AtanPositive.hi = N3.frac (18989590991974575547491683874211522499252827165919790036987901066981187358802455285050932653517544151000180875632436735617003823997941344679669454461428336394135969446882260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7163c7cba77fe45
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18989590991961165058157817255856685063735649145822152427474211662104968299893796179962728559692508805298196332313444301041410115197069357178662716837983387013853482544139257877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18989590991961165058157817255856685063735649145822152427474211662104968299893796179962728559692508805298196332313444301041410115197069357178662716837983387013853482544139257877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P03AtanShifted.hi) = q11EdgeS003G035082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18989590991974575547491683874211522499252827165919790036987901066981187358802455285050932653517544151000180875632436735617003823997941344679669454461428336394135969446882260971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18989590991974575547491683874211522499252827165919790036987901066981187358802455285050932653517544151000180875632436735617003823997941344679669454461428336394135969446882260971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P03AtanShifted.lo) = q11EdgeS003G035082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082P03AtanValue_exact : atanI q11EdgeS003G035082P03AtanArgument = q11EdgeS003G035082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082P03AtanArgument q11EdgeS003G035082P03AtanMagnitude q11EdgeS003G035082P03AtanPositive q11EdgeS003G035082P03AtanValue
    q11EdgeS003G035082P03AtanMagnitude_exact q11EdgeS003G035082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P03AtanArgument = N3.frac (726426200883043357877) (211192436162500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (211192436162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211192436162499999999 rfl
  have hInt7 : (0 : Int) * 211192436162500000000 ≤ (726426200883043357877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 726426200883043357877 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P03AtanPositive.lo = N3.frac (18989590991961165058157817255856685063735649145822152427474211662104968299893796179962728559692508805298196332313444301041410115197069357178662716837983387013853482544139257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46e193209ad4a693
  have hBridge10 : q11EdgeS003G035082P03AtanPositive.hi = N3.frac (18989590991974575547491683874211522499252827165919790036987901066981187358802455285050932653517544151000180875632436735617003823997941344679669454461428336394135969446882260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7163c7cba77fe45
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1416025303778 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18989590991961165058157817255856685063735649145822152427474211662104968299893796179962728559692508805298196332313444301041410115197069357178662716837983387013853482544139257877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1162588657943423277514924289579794595538056773908532870901086622903879556057574910635757927008308831330934037648416894656609759750922026853449296261865078472957197164899991552 rfl
  have hInt13 : (18989590991961165058157817255856685063735649145822152427474211662104968299893796179962728559692508805298196332313444301041410115197069357178662716837983387013853482544139257877 : Int) * 1099511627776 < ((1416025303778 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13582399335324747775959488699780125785621807322492452473326399344685155129847281621835932203873726444555235031004177445204409372360018726155269056264479113527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G035082P03AtanPositive.lo) = N3.frac (1416025303778) 1099511627776 := root129_rdn_cert (1416025303778 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1416025303780 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18989590991974575547491683874211522499252827165919790036987901066981187358802455285050932653517544151000180875632436735617003823997941344679669454461428336394135969446882260971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1162589621427623695436379189573715501900563166061648837409929908329451607167445636235710889650184173702122325436045040067286653072225796942028977575840499613317128443444330495 rfl
  have hInt17 : (18989590991974575547491683874211522499252827165919790036987901066981187358802455285050932653517544151000180875632436735617003823997941344679669454461428336394135969446882260971 : Int) * 1099511627776 ≤ (1416025303780 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13582398371840547358038033799786204879259300930339336506817556059259583078737410896235979241231851102184046743216549299793732479038714956066689374950503692386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G035082P03AtanPositive.hi) = N3.frac (1416025303780) 1099511627776 := root129_rup_cert (1416025303780 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082P03AtanValue.lo = N3.frac (708012651889) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G035082P03AtanValue.hi = N3.frac (354006325945) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1416025303778 : Int) * 549755813888 = (708012651889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082P03AtanPositive.lo) = q11EdgeS003G035082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1416025303780 : Int) * 274877906944 = (354006325945 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082P03AtanPositive.hi) = q11EdgeS003G035082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082P03 : EV := ⟨⟨((-70343869155 : Rat) / 549755813888), ((-140687738265 : Rat) / 1099511627776)⟩, ⟨((150795956899 : Rat) / 274877906944), ((1206367655243 : Rat) / 2199023255552)⟩, ⟨((708012651889 : Rat) / 549755813888), ((354006325945 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G035082P03AtU_exact : edge q11EdgeS003G035082P03U q11EdgeS003G035082Y = q11EdgeS003G035082P03 := by
  refine q11Edge082_exact q11EdgeS003G035082P03U q11EdgeS003G035082Y q11EdgeS003G035082P03LogArgument q11EdgeS003G035082P03AtanArgument q11EdgeS003G035082P03LogValue q11EdgeS003G035082P03AtanValue q11EdgeS003G035082P03
    q11EdgeS003G035082P03LogArgument_exact q11EdgeS003G035082P03AtanArgument_exact q11EdgeS003G035082P03LogValue_exact q11EdgeS003G035082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P03U = N3.frac (2179278602649130073631) (1311237612681720751250) := rfl
  have hBridge5 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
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
  have hInt17 : 0 < (1311237612681720751250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1311237612681720751249 rfl
  have hInt18 : (0 : Int) * 1311237612681720751250 ≤ (2179278602649130073631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2179278602649130073631 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082P03LogValue.lo = N3.frac (150795956899) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G035082P03LogValue.hi = N3.frac (1206367655243) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (150795956899 : Int) * (274877906944 : Int) = (150795956899 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P03LogValue.lo) = N3.frac (150795956899) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1206367655243 : Int) * (2199023255552 : Int) = (1206367655243 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P03LogValue.hi) = N3.frac (1206367655243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082P03AtanValue.lo = N3.frac (708012651889) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G035082P03AtanValue.hi = N3.frac (354006325945) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((150795956899 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-124081950045 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P03LogValue.lo) - (1 : Rat)) = N3.frac (-124081950045) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1311237612681720751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (72086050096039750190378254336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2179278602649130073631 : Int) * (-124081950045 : Int) * (72086050096039750190378254336000 : Int) = (-54081827741609352491797782752679 : Int) * 1311237612681720751250 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P03LogValue.lo) - (1 : Rat))) = N3.frac (-54081827741609352491797782752679) (72086050096039750190378254336000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4505378131002484386898640896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (708012651889 : Int) * (4505378131002484386898640896 : Int) = (2803629689743311891299296875 : Int) * 1048990090145376601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082P03AtanValue.lo) = N3.frac (2803629689743311891299296875) (4505378131002484386898640896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (72086050096039750190378254336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4505378131002484386898640896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (72086050096039750190378254336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-54081827741609352491797782752679 : Int) * 4505378131002484386898640896 + (2803629689743311891299296875 : Int) * 72086050096039750190378254336000) * (72086050096039750190378254336000 : Int) = (-9223752705716362231009032752679 : Int) * 72086050096039750190378254336000 * 4505378131002484386898640896 := rfl
  have hBridge57 : ((q11EdgeS003G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P03AtanValue.lo)) = N3.frac (-9223752705716362231009032752679) (72086050096039750190378254336000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1206367655243 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-992655600309 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P03LogValue.hi) - (1 : Rat)) = N3.frac (-992655600309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1311237612681720751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2883442003841590007615130173440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2179278602649130073631 : Int) * (-992655600309 : Int) * (2883442003841590007615130173440000 : Int) = (-2163273109553230890936805676351979 : Int) * 1311237612681720751250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2163273109553230890936805676351979) (2883442003841590007615130173440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2252689065501242193449320448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (354006325945 : Int) * (2252689065501242193449320448 : Int) = (1401814844873635874738671875 : Int) * 1048990090145376601 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082P03AtanValue.hi) = N3.frac (1401814844873635874738671875) (2252689065501242193449320448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2883442003841590007615130173440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2252689065501242193449320448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2883442003841590007615130173440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2163273109553230890936805676351979 : Int) * 2252689065501242193449320448 + (1401814844873635874738671875 : Int) * 2883442003841590007615130173440000) * (2883442003841590007615130173440000 : Int) = (-368950108114976971271305676351979 : Int) * 2883442003841590007615130173440000 * 2252689065501242193449320448 := rfl
  have hBridge77 : ((q11EdgeS003G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P03AtanValue.hi)) = N3.frac (-368950108114976971271305676351979) (2883442003841590007615130173440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (72086050096039750190378254336000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-140687738310 : Int) * 72086050096039750190378254336000 ≤ (-9223752705716362231009032752679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47709005367719981080405497348096 rfl
  have hInt80 : (-9223752705716362231009032752679 : Int) * 1099511627776 < ((-140687738310 : Int)+1) * 72086050096039750190378254336000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24377044728319769109972756987903 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P03AtanValue.lo))) = N3.frac (-140687738310) 1099511627776 := root129_rdn_cert (-140687738310 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2883442003841590007615130173440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-140687738265 : Int)-1) * 2883442003841590007615130173440000 < (-368950108114976971271305676351979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26664869370688375812845046071295 rfl
  have hInt84 : (-368950108114976971271305676351979 : Int) * 1099511627776 ≤ (-140687738265 : Int) * 2883442003841590007615130173440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2856777134470901631802285127368704 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P03AtanValue.hi))) = N3.frac (-140687738265) 1099511627776 := root129_rup_cert (-140687738265 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082P03.g.lo = N3.frac (-70343869155) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-140687738310 : Int) * 549755813888 = (-70343869155 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P03AtanValue.lo))) = q11EdgeS003G035082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082P03.g.hi = N3.frac (-140687738265) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-140687738265 : Int) * 1099511627776 = (-140687738265 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P03AtanValue.hi))) = q11EdgeS003G035082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082P03.l.lo = N3.frac (150795956899) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (150795956899 : Int) * 274877906944 = (150795956899 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P03LogValue.lo) = q11EdgeS003G035082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082P03.l.hi = N3.frac (1206367655243) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1206367655243 : Int) * 2199023255552 = (1206367655243 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P03LogValue.hi) = q11EdgeS003G035082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082P03.a.lo = N3.frac (708012651889) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (708012651889 : Int) * 549755813888 = (708012651889 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G035082P03AtanValue.lo = q11EdgeS003G035082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082P03.a.hi = N3.frac (354006325945) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (354006325945 : Int) * 274877906944 = (354006325945 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G035082P03AtanValue.hi = q11EdgeS003G035082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082P03_exact : edge (q11EdgeS003G035082X - pinnedEdge 3) q11EdgeS003G035082Y = q11EdgeS003G035082P03 := by
  rw [q11EdgeS003G035082P03U_exact]
  exact q11EdgeS003G035082P03AtU_exact

end Li2Lean.P0.Q11Data
end
