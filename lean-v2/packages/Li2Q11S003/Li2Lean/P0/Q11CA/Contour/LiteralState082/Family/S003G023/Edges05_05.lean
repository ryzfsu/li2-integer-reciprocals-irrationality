/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G023.Coordinates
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
def q11EdgeS003G023082P05U : Rat := ((3773290353981481719997 : Rat) / 2553852561469487202500)
def q11EdgeS003G023082P05LogArgument : Rat := ((14943740639455040217959985944570269509680009 : Rat) / 6522162905724260910143119438311276006250000)
def q11EdgeS003G023082P05AtanArgument : Rat := ((290253104152421670769 : Rat) / 64634637425000000000)
theorem q11EdgeS003G023082P05U_exact : q11EdgeS003G023082X - pinnedEdge 5 = q11EdgeS003G023082P05U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 32 - (28 : Int) * 5107705122938974405000) * (2553852561469487202500 : Int) = (3773290353981481719997 : Int) * 5107705122938974405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G023082X - pinnedEdge 5) = N3.frac (3773290353981481719997) (2553852561469487202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082P05U = N3.frac (3773290353981481719997) (2553852561469487202500) := rfl
  have hInt9 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3773290353981481719997 : Int) * 2553852561469487202500 = (3773290353981481719997 : Int) * 2553852561469487202500 := rfl
  have hBridge12 : (q11EdgeS003G023082X - pinnedEdge 5) = q11EdgeS003G023082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082P05LogArgument_exact : q11EdgeS003G023082P05U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082P05LogArgument := by
  have hBridge1 : q11EdgeS003G023082P05U = N3.frac (3773290353981481719997) (2553852561469487202500) := rfl
  have hInt2 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3773290353981481719997 : Int) * (3773290353981481719997 : Int) * (6522162905724260910143119438311276006250000 : Int) = (14237720095449695621384360944570269509680009 : Int) * 2553852561469487202500 * 2553852561469487202500 := rfl
  have hBridge6 : (q11EdgeS003G023082P05U * q11EdgeS003G023082P05U) = N3.frac (14237720095449695621384360944570269509680009) (6522162905724260910143119438311276006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05U ^ 2) = (q11EdgeS003G023082P05U * q11EdgeS003G023082P05U) := pow_two q11EdgeS003G023082P05U
  have hBridge8 : (q11EdgeS003G023082P05U ^ 2) = N3.frac (14237720095449695621384360944570269509680009) (6522162905724260910143119438311276006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt10 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (336100114610000000 : Int) * (336100114610000000 : Int) * (1043546064915881745622899110129804161 : Int) = (112963287040855135452100000000000000 : Int) * 1021541024587794881 * 1021541024587794881 := rfl
  have hBridge14 : (q11EdgeS003G023082Y * q11EdgeS003G023082Y) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G023082Y ^ 2) = (q11EdgeS003G023082Y * q11EdgeS003G023082Y) := pow_two q11EdgeS003G023082Y
  have hBridge16 : (q11EdgeS003G023082Y ^ 2) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := hBridge15.trans hBridge14
  have hInt17 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14237720095449695621384360944570269509680009 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 6522162905724260910143119438311276006250000) * (6522162905724260910143119438311276006250000 : Int) = (14943740639455040217959985944570269509680009 : Int) * 6522162905724260910143119438311276006250000 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082P05U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (14943740639455040217959985944570269509680009) (6522162905724260910143119438311276006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082P05LogArgument = N3.frac (14943740639455040217959985944570269509680009) (6522162905724260910143119438311276006250000) := rfl
  have hInt23 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14943740639455040217959985944570269509680009 : Int) * 6522162905724260910143119438311276006250000 = (14943740639455040217959985944570269509680009 : Int) * 6522162905724260910143119438311276006250000 := rfl
  have hBridge26 : ((q11EdgeS003G023082P05U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082P05AtanArgument_exact : q11EdgeS003G023082P05U / q11EdgeS003G023082Y = q11EdgeS003G023082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G023082P05U = N3.frac (3773290353981481719997) (2553852561469487202500) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64634637425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3773290353981481719997 : Int) * 1021541024587794881 * (64634637425000000000 : Int) = (290253104152421670769 : Int) * 2553852561469487202500 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082P05U / q11EdgeS003G023082Y) = N3.frac (290253104152421670769) (64634637425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082P05AtanArgument = N3.frac (290253104152421670769) (64634637425000000000) := rfl
  have hInt10 : (64634637425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (64634637425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (290253104152421670769 : Int) * 64634637425000000000 = (290253104152421670769 : Int) * 64634637425000000000 := rfl
  have hBridge13 : (q11EdgeS003G023082P05U / q11EdgeS003G023082Y) = q11EdgeS003G023082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082P05LogK : Int := 1
def q11EdgeS003G023082P05LogDown : Rat := ((629807045341 : Rat) / 549755813888)
def q11EdgeS003G023082P05LogUp : Rat := ((1259614090683 : Rat) / 1099511627776)
def q11EdgeS003G023082P05LogY : Rat := ((80051231453 : Rat) / 1179562859229)
theorem q11EdgeS003G023082P05LogK_exact : logRed q11EdgeS003G023082P05LogArgument = q11EdgeS003G023082P05LogK := by
  have hBridge1 : q11EdgeS003G023082P05LogArgument = N3.frac (14943740639455040217959985944570269509680009) (6522162905724260910143119438311276006250000) := rfl
  have hInt2 : (6522162905724260910143119438311276006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2132083494285140627604498864682961094641111 : Int) * 14943740639455040217959985944570269509680009 + (4885082329405890516390303728202672717233009 : Int) * 6522162905724260910143119438311276006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082P05LogArgument.num = (14943740639455040217959985944570269509680009 : Int) ∧ q11EdgeS003G023082P05LogArgument.den = (6522162905724260910143119438311276006250000 : Nat) := N3.canonical hInt2 (-2132083494285140627604498864682961094641111) (4885082329405890516390303728202672717233009) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14943740639455040217959985944570269509680009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14943740639455040217959985944570269509680009 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14943740639455040217959985944570269509680009 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6522162905724260910143119438311276006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6522162905724260910143119438311276006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6522162905724260910143119438311276006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13044325811448521820286238876622552012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14943740639455040217959985944570269509680009 : Int) * 1 * (13044325811448521820286238876622552012500000 : Int) = (14943740639455040217959985944570269509680009 : Int) * 6522162905724260910143119438311276006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082P05LogArgument / pow2z (1 : Int)) = N3.frac (14943740639455040217959985944570269509680009) (13044325811448521820286238876622552012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13044325811448521820286238876622552012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13044325811448521820286238876622552012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14943740639455040217959985944570269509680009 : Int) * 3 ≤ (4 : Int) * 13044325811448521820286238876622552012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7346081327428966627264997672779399520959973 rfl
  have hBridge42 : (q11EdgeS003G023082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (13044325811448521820286238876622552012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13044325811448521820286238876622552012499999 rfl
  have hInt45 : (2 : Int) * 13044325811448521820286238876622552012500000 ≤ (14943740639455040217959985944570269509680009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18742570295468077013307480080465704504040027 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G023082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G023082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14943740639455040217959985944570269509680009 : Int) - (Nat.log2 6522162905724260910143119438311276006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G023082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G023082P05LogDown_exact : rdn (q11EdgeS003G023082P05LogArgument / pow2z q11EdgeS003G023082P05LogK) = q11EdgeS003G023082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G023082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P05LogArgument = N3.frac (14943740639455040217959985944570269509680009) (6522162905724260910143119438311276006250000) := rfl
  have hInt10 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13044325811448521820286238876622552012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14943740639455040217959985944570269509680009 : Int) * 1 * (13044325811448521820286238876622552012500000 : Int) = (14943740639455040217959985944570269509680009 : Int) * 6522162905724260910143119438311276006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P05LogArgument / pow2z q11EdgeS003G023082P05LogK) = N3.frac (14943740639455040217959985944570269509680009) (13044325811448521820286238876622552012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13044325811448521820286238876622552012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1259614090682 : Int) * 13044325811448521820286238876622552012500000 ≤ (14943740639455040217959985944570269509680009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2102801703843772413784896843851486951329984 rfl
  have hInt18 : (14943740639455040217959985944570269509680009 : Int) * 1099511627776 < ((1259614090682 : Int)+1) * 13044325811448521820286238876622552012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10941524107604749406501342032771065061170015 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082P05LogArgument / pow2z q11EdgeS003G023082P05LogK)) = N3.frac (1259614090682) 1099511627776 := root129_rdn_cert (1259614090682 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P05LogDown = N3.frac (629807045341) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1259614090682 : Int) * 549755813888 = (629807045341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082P05LogArgument / pow2z q11EdgeS003G023082P05LogK)) = q11EdgeS003G023082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P05LogUp_exact : rup (q11EdgeS003G023082P05LogArgument / pow2z q11EdgeS003G023082P05LogK) = q11EdgeS003G023082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G023082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P05LogArgument = N3.frac (14943740639455040217959985944570269509680009) (6522162905724260910143119438311276006250000) := rfl
  have hInt10 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13044325811448521820286238876622552012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14943740639455040217959985944570269509680009 : Int) * 1 * (13044325811448521820286238876622552012500000 : Int) = (14943740639455040217959985944570269509680009 : Int) * 6522162905724260910143119438311276006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P05LogArgument / pow2z q11EdgeS003G023082P05LogK) = N3.frac (14943740639455040217959985944570269509680009) (13044325811448521820286238876622552012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13044325811448521820286238876622552012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1259614090683 : Int)-1) * 13044325811448521820286238876622552012500000 < (14943740639455040217959985944570269509680009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2102801703843772413784896843851486951329983 rfl
  have hInt18 : (14943740639455040217959985944570269509680009 : Int) * 1099511627776 ≤ (1259614090683 : Int) * 13044325811448521820286238876622552012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10941524107604749406501342032771065061170016 rfl
  have hBridge19 : (rup (q11EdgeS003G023082P05LogArgument / pow2z q11EdgeS003G023082P05LogK)) = N3.frac (1259614090683) 1099511627776 := root129_rup_cert (1259614090683 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P05LogUp = N3.frac (1259614090683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1259614090683 : Int) * 1099511627776 = (1259614090683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082P05LogArgument / pow2z q11EdgeS003G023082P05LogK)) = q11EdgeS003G023082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P05LogY_exact : logCoordinate q11EdgeS003G023082P05LogDown = q11EdgeS003G023082P05LogY := by
  have hBridge1 : q11EdgeS003G023082P05LogDown = N3.frac (629807045341) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((629807045341 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (80051231453 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082P05LogDown - (1 : Rat)) = N3.frac (80051231453) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((629807045341 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1179562859229 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082P05LogDown + (1 : Rat)) = N3.frac (1179562859229) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80051231453 : Int) * 549755813888 * (1179562859229 : Int) = (80051231453 : Int) * 549755813888 * (1179562859229 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082P05LogDown - (1 : Rat)) / (q11EdgeS003G023082P05LogDown + (1 : Rat))) = N3.frac (80051231453) (1179562859229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082P05LogDown = ((q11EdgeS003G023082P05LogDown - (1 : Rat)) / (q11EdgeS003G023082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082P05LogDown = N3.frac (80051231453) (1179562859229) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hInt23 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80051231453 : Int) * 1179562859229 = (80051231453 : Int) * 1179562859229 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082P05LogDown = q11EdgeS003G023082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082P05LogH0 : Rat := ((670221638158900491568408150272185502624772869444900044758577523457455648927971092311295777908541501002132516919127807820964 : Rat) / 669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795)
def q11EdgeS003G023082P05LogH1 : Rat := ((160764208069419544670862493769494763214200812199322313201985188341743279726803330493438894767768441 : Rat) / 480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995)
def q11EdgeS003G023082P05LogH2 : Rat := ((69362943210123857071717659088237324763126432520067931665412609242336677664 : Rat) / 345673440216863926765519797493365132470765814763957028072098256375454342195)
def q11EdgeS003G023082P05LogH3 : Rat := ((7123846913748609768604557752587064593116643696205 : Rat) / 49688264548080566874255499609706946595918879403679)
def q11EdgeS003G023082P05LogH4 : Rat := ((568989915722655791245916 : Rat) / 5101684642532476791739617)
def q11EdgeS003G023082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P05LogP1 : Rat := ((6408199657141776491209 : Rat) / 1391368538872493670474441)
def q11EdgeS003G023082P05LogP2 : Rat := ((41065022845791981773692455204085535654281681 : Rat) / 1935906410964177930165798686092478438802034262481)
def q11EdgeS003G023082P05LogP3 : Rat := ((263152865320923396346020054128889391181140798012156739809506242329 : Rat) / 2693559274417121507263790629818429603668305050108756062899466932795748121)
def q11EdgeS003G023082P05LogP4 : Rat := ((1686336101325417393284635821049684365284267477611935472353477932128789243253188092185761 : Rat) / 3747733632012204571706643159370817492861522203250727159677984139995919396208708727549441604275361)
def q11EdgeS003G023082P05LogP5 : Rat := ((10806378426339339800473419744127775595690722630096009765867343441234374635025402283303177404596975026011475049 : Rat) / 5214478667656124945647224601206084937612472516813501426629475669001908341140369777504431245574281973164400033638876548201)
def q11EdgeS003G023082P05LogP6 : Rat := ((69249430526612047490963243505209322944869758042378558133948424835015788758435632221701729801458907043708910953029166631617671344241 : Rat) / 7255261564798490084724473582505480529308085456854025226484915467905458514797176861547833398287110515724262909413831295160709870714484616075030641)
theorem q11EdgeS003G023082P05LogH6_exact : hsum (q11EdgeS003G023082P05LogY ^ 2) 6 0 = q11EdgeS003G023082P05LogH6 := by
  have hBridge1 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hInt2 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80051231453 : Int) * (80051231453 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1179562859229 * 1179562859229 := rfl
  have hBridge6 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05LogY ^ 2) = (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) := pow_two q11EdgeS003G023082P05LogY
  have hBridge8 : (q11EdgeS003G023082P05LogY ^ 2) = N3.frac (6408199657141776491209) (1391368538872493670474441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082P05LogH5_exact : hsum (q11EdgeS003G023082P05LogY ^ 2) 5 1 = q11EdgeS003G023082P05LogH5 := by
  have hBridge1 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hInt2 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80051231453 : Int) * (80051231453 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1179562859229 * 1179562859229 := rfl
  have hBridge6 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05LogY ^ 2) = (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) := pow_two q11EdgeS003G023082P05LogY
  have hBridge8 : (q11EdgeS003G023082P05LogY ^ 2) = N3.frac (6408199657141776491209) (1391368538872493670474441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6408199657141776491209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1391368538872493670474441 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH6)) = q11EdgeS003G023082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P05LogY ^ 2) 5 0 q11EdgeS003G023082P05LogH6 q11EdgeS003G023082P05LogH5 q11EdgeS003G023082P05LogH6_exact hBridge32
theorem q11EdgeS003G023082P05LogH4_exact : hsum (q11EdgeS003G023082P05LogY ^ 2) 4 2 = q11EdgeS003G023082P05LogH4 := by
  have hBridge1 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hInt2 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80051231453 : Int) * (80051231453 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1179562859229 * 1179562859229 := rfl
  have hBridge6 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05LogY ^ 2) = (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) := pow_two q11EdgeS003G023082P05LogY
  have hBridge8 : (q11EdgeS003G023082P05LogY ^ 2) = N3.frac (6408199657141776491209) (1391368538872493670474441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P05LogH4 = N3.frac (568989915722655791245916) (5101684642532476791739617) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15305053927597430375218851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6408199657141776491209 : Int) * (1 : Int) * (15305053927597430375218851 : Int) = (6408199657141776491209 : Int) * 1391368538872493670474441 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH5) = N3.frac (6408199657141776491209) (15305053927597430375218851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15305053927597430375218851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5101684642532476791739617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15305053927597430375218851 + (6408199657141776491209 : Int) * 9) * (5101684642532476791739617 : Int) = (568989915722655791245916 : Int) * 9 * 15305053927597430375218851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH5)) = N3.frac (568989915722655791245916) (5101684642532476791739617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5101684642532476791739617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5101684642532476791739617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (568989915722655791245916 : Int) * 5101684642532476791739617 = (568989915722655791245916 : Int) * 5101684642532476791739617 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH5)) = q11EdgeS003G023082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P05LogY ^ 2) 4 1 q11EdgeS003G023082P05LogH5 q11EdgeS003G023082P05LogH4 q11EdgeS003G023082P05LogH5_exact hBridge32
theorem q11EdgeS003G023082P05LogH3_exact : hsum (q11EdgeS003G023082P05LogY ^ 2) 3 3 = q11EdgeS003G023082P05LogH3 := by
  have hBridge1 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hInt2 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80051231453 : Int) * (80051231453 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1179562859229 * 1179562859229 := rfl
  have hBridge6 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05LogY ^ 2) = (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) := pow_two q11EdgeS003G023082P05LogY
  have hBridge8 : (q11EdgeS003G023082P05LogY ^ 2) = N3.frac (6408199657141776491209) (1391368538872493670474441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P05LogH3 = N3.frac (7123846913748609768604557752587064593116643696205) (49688264548080566874255499609706946595918879403679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P05LogH4 = N3.frac (568989915722655791245916) (5101684642532476791739617) := rfl
  have hInt19 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5101684642532476791739617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7098323506868652410607928515672420942274125629097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6408199657141776491209 : Int) * (568989915722655791245916 : Int) * (7098323506868652410607928515672420942274125629097 : Int) = (3646200982851051142375605273520521548931152444 : Int) * 1391368538872493670474441 * 5101684642532476791739617 := rfl
  have hBridge23 : ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH4) = N3.frac (3646200982851051142375605273520521548931152444) (7098323506868652410607928515672420942274125629097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7098323506868652410607928515672420942274125629097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49688264548080566874255499609706946595918879403679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7098323506868652410607928515672420942274125629097 + (3646200982851051142375605273520521548931152444 : Int) * 7) * (49688264548080566874255499609706946595918879403679 : Int) = (7123846913748609768604557752587064593116643696205 : Int) * 7 * 7098323506868652410607928515672420942274125629097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH4)) = N3.frac (7123846913748609768604557752587064593116643696205) (49688264548080566874255499609706946595918879403679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49688264548080566874255499609706946595918879403679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49688264548080566874255499609706946595918879403679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7123846913748609768604557752587064593116643696205 : Int) * 49688264548080566874255499609706946595918879403679 = (7123846913748609768604557752587064593116643696205 : Int) * 49688264548080566874255499609706946595918879403679 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH4)) = q11EdgeS003G023082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P05LogY ^ 2) 3 2 q11EdgeS003G023082P05LogH4 q11EdgeS003G023082P05LogH3 q11EdgeS003G023082P05LogH4_exact hBridge32
theorem q11EdgeS003G023082P05LogH2_exact : hsum (q11EdgeS003G023082P05LogY ^ 2) 2 4 = q11EdgeS003G023082P05LogH2 := by
  have hBridge1 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hInt2 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80051231453 : Int) * (80051231453 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1179562859229 * 1179562859229 := rfl
  have hBridge6 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05LogY ^ 2) = (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) := pow_two q11EdgeS003G023082P05LogY
  have hBridge8 : (q11EdgeS003G023082P05LogY ^ 2) = N3.frac (6408199657141776491209) (1391368538872493670474441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P05LogH2 = N3.frac (69362943210123857071717659088237324763126432520067931665412609242336677664) (345673440216863926765519797493365132470765814763957028072098256375454342195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P05LogH3 = N3.frac (7123846913748609768604557752587064593116643696205) (49688264548080566874255499609706946595918879403679) := rfl
  have hInt19 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49688264548080566874255499609706946595918879403679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69134688043372785353103959498673026494153162952791405614419651275090868439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6408199657141776491209 : Int) * (7123846913748609768604557752587064593116643696205 : Int) * (69134688043372785353103959498673026494153162952791405614419651275090868439 : Int) = (45651033350214343722739917912859653794653913455305210198591593449161845 : Int) * 1391368538872493670474441 * 49688264548080566874255499609706946595918879403679 := rfl
  have hBridge23 : ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH3) = N3.frac (45651033350214343722739917912859653794653913455305210198591593449161845) (69134688043372785353103959498673026494153162952791405614419651275090868439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69134688043372785353103959498673026494153162952791405614419651275090868439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (345673440216863926765519797493365132470765814763957028072098256375454342195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69134688043372785353103959498673026494153162952791405614419651275090868439 + (45651033350214343722739917912859653794653913455305210198591593449161845 : Int) * 5) * (345673440216863926765519797493365132470765814763957028072098256375454342195 : Int) = (69362943210123857071717659088237324763126432520067931665412609242336677664 : Int) * 5 * 69134688043372785353103959498673026494153162952791405614419651275090868439 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH3)) = N3.frac (69362943210123857071717659088237324763126432520067931665412609242336677664) (345673440216863926765519797493365132470765814763957028072098256375454342195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (345673440216863926765519797493365132470765814763957028072098256375454342195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345673440216863926765519797493365132470765814763957028072098256375454342195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69362943210123857071717659088237324763126432520067931665412609242336677664 : Int) * 345673440216863926765519797493365132470765814763957028072098256375454342195 = (69362943210123857071717659088237324763126432520067931665412609242336677664 : Int) * 345673440216863926765519797493365132470765814763957028072098256375454342195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH3)) = q11EdgeS003G023082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P05LogY ^ 2) 2 3 q11EdgeS003G023082P05LogH3 q11EdgeS003G023082P05LogH2 q11EdgeS003G023082P05LogH3_exact hBridge32
theorem q11EdgeS003G023082P05LogH1_exact : hsum (q11EdgeS003G023082P05LogY ^ 2) 1 5 = q11EdgeS003G023082P05LogH1 := by
  have hBridge1 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hInt2 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80051231453 : Int) * (80051231453 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1179562859229 * 1179562859229 := rfl
  have hBridge6 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05LogY ^ 2) = (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) := pow_two q11EdgeS003G023082P05LogY
  have hBridge8 : (q11EdgeS003G023082P05LogY ^ 2) = N3.frac (6408199657141776491209) (1391368538872493670474441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P05LogH1 = N3.frac (160764208069419544670862493769494763214200812199322313201985188341743279726803330493438894767768441) (480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P05LogH2 = N3.frac (69362943210123857071717659088237324763126432520067931665412609242336677664) (345673440216863926765519797493365132470765814763957028072098256375454342195) := rfl
  have hInt19 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (345673440216863926765519797493365132470765814763957028072098256375454342195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6408199657141776491209 : Int) * (69362943210123857071717659088237324763126432520067931665412609242336677664 : Int) * (480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995 : Int) = (444491588897460214522758618632014908457917949152318037982533464140061111208568259379448362655776 : Int) * 1391368538872493670474441 * 345673440216863926765519797493365132470765814763957028072098256375454342195 := rfl
  have hBridge23 : ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH2) = N3.frac (444491588897460214522758618632014908457917949152318037982533464140061111208568259379448362655776) (480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995 + (444491588897460214522758618632014908457917949152318037982533464140061111208568259379448362655776 : Int) * 3) * (480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995 : Int) = (160764208069419544670862493769494763214200812199322313201985188341743279726803330493438894767768441 : Int) * 3 * 480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH2)) = N3.frac (160764208069419544670862493769494763214200812199322313201985188341743279726803330493438894767768441) (480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160764208069419544670862493769494763214200812199322313201985188341743279726803330493438894767768441 : Int) * 480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995 = (160764208069419544670862493769494763214200812199322313201985188341743279726803330493438894767768441 : Int) * 480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH2)) = q11EdgeS003G023082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P05LogY ^ 2) 1 4 q11EdgeS003G023082P05LogH2 q11EdgeS003G023082P05LogH1 q11EdgeS003G023082P05LogH2_exact hBridge32
theorem q11EdgeS003G023082P05LogH0_exact : hsum (q11EdgeS003G023082P05LogY ^ 2) 0 6 = q11EdgeS003G023082P05LogH0 := by
  have hBridge1 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hInt2 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80051231453 : Int) * (80051231453 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1179562859229 * 1179562859229 := rfl
  have hBridge6 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05LogY ^ 2) = (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) := pow_two q11EdgeS003G023082P05LogY
  have hBridge8 : (q11EdgeS003G023082P05LogY ^ 2) = N3.frac (6408199657141776491209) (1391368538872493670474441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P05LogH0 = N3.frac (670221638158900491568408150272185502624772869444900044758577523457455648927971092311295777908541501002132516919127807820964) (669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P05LogH1 = N3.frac (160764208069419544670862493769494763214200812199322313201985188341743279726803330493438894767768441) (480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995) := rfl
  have hInt19 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6408199657141776491209 : Int) * (160764208069419544670862493769494763214200812199322313201985188341743279726803330493438894767768441 : Int) * (669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795 : Int) = (1030209143031123543680993117404602297838896453834028341128145935544078481623637531560434726508647779367845935471984135169 : Int) * 1391368538872493670474441 * 480959149441566253369019205452588244917228682750509985492007964632809655846784286702178339215337995 := rfl
  have hBridge23 : ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH1) = N3.frac (1030209143031123543680993117404602297838896453834028341128145935544078481623637531560434726508647779367845935471984135169) (669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795 + (1030209143031123543680993117404602297838896453834028341128145935544078481623637531560434726508647779367845935471984135169 : Int) * 1) * (669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795 : Int) = (670221638158900491568408150272185502624772869444900044758577523457455648927971092311295777908541501002132516919127807820964 : Int) * 1 * 669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH1)) = N3.frac (670221638158900491568408150272185502624772869444900044758577523457455648927971092311295777908541501002132516919127807820964) (669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (670221638158900491568408150272185502624772869444900044758577523457455648927971092311295777908541501002132516919127807820964 : Int) * 669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795 = (670221638158900491568408150272185502624772869444900044758577523457455648927971092311295777908541501002132516919127807820964 : Int) * 669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P05LogY ^ 2) * q11EdgeS003G023082P05LogH1)) = q11EdgeS003G023082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P05LogY ^ 2) 0 5 q11EdgeS003G023082P05LogH1 q11EdgeS003G023082P05LogH0 q11EdgeS003G023082P05LogH1_exact hBridge32
theorem q11EdgeS003G023082P05LogP0_exact : (q11EdgeS003G023082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P05LogP0 := by
  have hBridge1 : q11EdgeS003G023082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082P05LogP1_exact : (q11EdgeS003G023082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P05LogP1 := by
  have hBridge1 : q11EdgeS003G023082P05LogP1 = N3.frac (6408199657141776491209) (1391368538872493670474441) := rfl
  have hBridge2 : q11EdgeS003G023082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hInt4 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80051231453 : Int) * (80051231453 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1179562859229 * 1179562859229 := rfl
  have hBridge8 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P05LogY ^ 2) = (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) := pow_two q11EdgeS003G023082P05LogY
  have hBridge10 : (q11EdgeS003G023082P05LogY ^ 2) = N3.frac (6408199657141776491209) (1391368538872493670474441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6408199657141776491209 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1 * 1391368538872493670474441 := rfl
  have hBridge15 : (q11EdgeS003G023082P05LogP0 * (q11EdgeS003G023082P05LogY ^ 2)) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6408199657141776491209 : Int) * 1391368538872493670474441 = (6408199657141776491209 : Int) * 1391368538872493670474441 := rfl
  have hBridge19 : (q11EdgeS003G023082P05LogP0 * (q11EdgeS003G023082P05LogY ^ 2)) = q11EdgeS003G023082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P05LogY ^ 2) 0 q11EdgeS003G023082P05LogP0 q11EdgeS003G023082P05LogP1 q11EdgeS003G023082P05LogP0_exact hBridge19
theorem q11EdgeS003G023082P05LogP2_exact : (q11EdgeS003G023082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P05LogP2 := by
  have hBridge1 : q11EdgeS003G023082P05LogP2 = N3.frac (41065022845791981773692455204085535654281681) (1935906410964177930165798686092478438802034262481) := rfl
  have hBridge2 : q11EdgeS003G023082P05LogP1 = N3.frac (6408199657141776491209) (1391368538872493670474441) := rfl
  have hBridge3 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hInt4 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80051231453 : Int) * (80051231453 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1179562859229 * 1179562859229 := rfl
  have hBridge8 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P05LogY ^ 2) = (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) := pow_two q11EdgeS003G023082P05LogY
  have hBridge10 : (q11EdgeS003G023082P05LogY ^ 2) = N3.frac (6408199657141776491209) (1391368538872493670474441) := hBridge9.trans hBridge8
  have hInt11 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1935906410964177930165798686092478438802034262481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6408199657141776491209 : Int) * (6408199657141776491209 : Int) * (1935906410964177930165798686092478438802034262481 : Int) = (41065022845791981773692455204085535654281681 : Int) * 1391368538872493670474441 * 1391368538872493670474441 := rfl
  have hBridge15 : (q11EdgeS003G023082P05LogP1 * (q11EdgeS003G023082P05LogY ^ 2)) = N3.frac (41065022845791981773692455204085535654281681) (1935906410964177930165798686092478438802034262481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1935906410964177930165798686092478438802034262481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1935906410964177930165798686092478438802034262481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41065022845791981773692455204085535654281681 : Int) * 1935906410964177930165798686092478438802034262481 = (41065022845791981773692455204085535654281681 : Int) * 1935906410964177930165798686092478438802034262481 := rfl
  have hBridge19 : (q11EdgeS003G023082P05LogP1 * (q11EdgeS003G023082P05LogY ^ 2)) = q11EdgeS003G023082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P05LogY ^ 2) 1 q11EdgeS003G023082P05LogP1 q11EdgeS003G023082P05LogP2 q11EdgeS003G023082P05LogP1_exact hBridge19
theorem q11EdgeS003G023082P05LogP3_exact : (q11EdgeS003G023082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P05LogP3 := by
  have hBridge1 : q11EdgeS003G023082P05LogP3 = N3.frac (263152865320923396346020054128889391181140798012156739809506242329) (2693559274417121507263790629818429603668305050108756062899466932795748121) := rfl
  have hBridge2 : q11EdgeS003G023082P05LogP2 = N3.frac (41065022845791981773692455204085535654281681) (1935906410964177930165798686092478438802034262481) := rfl
  have hBridge3 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hInt4 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80051231453 : Int) * (80051231453 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1179562859229 * 1179562859229 := rfl
  have hBridge8 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P05LogY ^ 2) = (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) := pow_two q11EdgeS003G023082P05LogY
  have hBridge10 : (q11EdgeS003G023082P05LogY ^ 2) = N3.frac (6408199657141776491209) (1391368538872493670474441) := hBridge9.trans hBridge8
  have hInt11 : (1935906410964177930165798686092478438802034262481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2693559274417121507263790629818429603668305050108756062899466932795748121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41065022845791981773692455204085535654281681 : Int) * (6408199657141776491209 : Int) * (2693559274417121507263790629818429603668305050108756062899466932795748121 : Int) = (263152865320923396346020054128889391181140798012156739809506242329 : Int) * 1935906410964177930165798686092478438802034262481 * 1391368538872493670474441 := rfl
  have hBridge15 : (q11EdgeS003G023082P05LogP2 * (q11EdgeS003G023082P05LogY ^ 2)) = N3.frac (263152865320923396346020054128889391181140798012156739809506242329) (2693559274417121507263790629818429603668305050108756062899466932795748121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2693559274417121507263790629818429603668305050108756062899466932795748121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2693559274417121507263790629818429603668305050108756062899466932795748121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (263152865320923396346020054128889391181140798012156739809506242329 : Int) * 2693559274417121507263790629818429603668305050108756062899466932795748121 = (263152865320923396346020054128889391181140798012156739809506242329 : Int) * 2693559274417121507263790629818429603668305050108756062899466932795748121 := rfl
  have hBridge19 : (q11EdgeS003G023082P05LogP2 * (q11EdgeS003G023082P05LogY ^ 2)) = q11EdgeS003G023082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P05LogY ^ 2) 2 q11EdgeS003G023082P05LogP2 q11EdgeS003G023082P05LogP3 q11EdgeS003G023082P05LogP2_exact hBridge19
theorem q11EdgeS003G023082P05LogP4_exact : (q11EdgeS003G023082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P05LogP4 := by
  have hBridge1 : q11EdgeS003G023082P05LogP4 = N3.frac (1686336101325417393284635821049684365284267477611935472353477932128789243253188092185761) (3747733632012204571706643159370817492861522203250727159677984139995919396208708727549441604275361) := rfl
  have hBridge2 : q11EdgeS003G023082P05LogP3 = N3.frac (263152865320923396346020054128889391181140798012156739809506242329) (2693559274417121507263790629818429603668305050108756062899466932795748121) := rfl
  have hBridge3 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hInt4 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80051231453 : Int) * (80051231453 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1179562859229 * 1179562859229 := rfl
  have hBridge8 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P05LogY ^ 2) = (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) := pow_two q11EdgeS003G023082P05LogY
  have hBridge10 : (q11EdgeS003G023082P05LogY ^ 2) = N3.frac (6408199657141776491209) (1391368538872493670474441) := hBridge9.trans hBridge8
  have hInt11 : (2693559274417121507263790629818429603668305050108756062899466932795748121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3747733632012204571706643159370817492861522203250727159677984139995919396208708727549441604275361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (263152865320923396346020054128889391181140798012156739809506242329 : Int) * (6408199657141776491209 : Int) * (3747733632012204571706643159370817492861522203250727159677984139995919396208708727549441604275361 : Int) = (1686336101325417393284635821049684365284267477611935472353477932128789243253188092185761 : Int) * 2693559274417121507263790629818429603668305050108756062899466932795748121 * 1391368538872493670474441 := rfl
  have hBridge15 : (q11EdgeS003G023082P05LogP3 * (q11EdgeS003G023082P05LogY ^ 2)) = N3.frac (1686336101325417393284635821049684365284267477611935472353477932128789243253188092185761) (3747733632012204571706643159370817492861522203250727159677984139995919396208708727549441604275361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3747733632012204571706643159370817492861522203250727159677984139995919396208708727549441604275361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3747733632012204571706643159370817492861522203250727159677984139995919396208708727549441604275361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1686336101325417393284635821049684365284267477611935472353477932128789243253188092185761 : Int) * 3747733632012204571706643159370817492861522203250727159677984139995919396208708727549441604275361 = (1686336101325417393284635821049684365284267477611935472353477932128789243253188092185761 : Int) * 3747733632012204571706643159370817492861522203250727159677984139995919396208708727549441604275361 := rfl
  have hBridge19 : (q11EdgeS003G023082P05LogP3 * (q11EdgeS003G023082P05LogY ^ 2)) = q11EdgeS003G023082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P05LogY ^ 2) 3 q11EdgeS003G023082P05LogP3 q11EdgeS003G023082P05LogP4 q11EdgeS003G023082P05LogP3_exact hBridge19
theorem q11EdgeS003G023082P05LogP5_exact : (q11EdgeS003G023082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P05LogP5 := by
  have hBridge1 : q11EdgeS003G023082P05LogP5 = N3.frac (10806378426339339800473419744127775595690722630096009765867343441234374635025402283303177404596975026011475049) (5214478667656124945647224601206084937612472516813501426629475669001908341140369777504431245574281973164400033638876548201) := rfl
  have hBridge2 : q11EdgeS003G023082P05LogP4 = N3.frac (1686336101325417393284635821049684365284267477611935472353477932128789243253188092185761) (3747733632012204571706643159370817492861522203250727159677984139995919396208708727549441604275361) := rfl
  have hBridge3 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hInt4 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80051231453 : Int) * (80051231453 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1179562859229 * 1179562859229 := rfl
  have hBridge8 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P05LogY ^ 2) = (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) := pow_two q11EdgeS003G023082P05LogY
  have hBridge10 : (q11EdgeS003G023082P05LogY ^ 2) = N3.frac (6408199657141776491209) (1391368538872493670474441) := hBridge9.trans hBridge8
  have hInt11 : (3747733632012204571706643159370817492861522203250727159677984139995919396208708727549441604275361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5214478667656124945647224601206084937612472516813501426629475669001908341140369777504431245574281973164400033638876548201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1686336101325417393284635821049684365284267477611935472353477932128789243253188092185761 : Int) * (6408199657141776491209 : Int) * (5214478667656124945647224601206084937612472516813501426629475669001908341140369777504431245574281973164400033638876548201 : Int) = (10806378426339339800473419744127775595690722630096009765867343441234374635025402283303177404596975026011475049 : Int) * 3747733632012204571706643159370817492861522203250727159677984139995919396208708727549441604275361 * 1391368538872493670474441 := rfl
  have hBridge15 : (q11EdgeS003G023082P05LogP4 * (q11EdgeS003G023082P05LogY ^ 2)) = N3.frac (10806378426339339800473419744127775595690722630096009765867343441234374635025402283303177404596975026011475049) (5214478667656124945647224601206084937612472516813501426629475669001908341140369777504431245574281973164400033638876548201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5214478667656124945647224601206084937612472516813501426629475669001908341140369777504431245574281973164400033638876548201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5214478667656124945647224601206084937612472516813501426629475669001908341140369777504431245574281973164400033638876548201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10806378426339339800473419744127775595690722630096009765867343441234374635025402283303177404596975026011475049 : Int) * 5214478667656124945647224601206084937612472516813501426629475669001908341140369777504431245574281973164400033638876548201 = (10806378426339339800473419744127775595690722630096009765867343441234374635025402283303177404596975026011475049 : Int) * 5214478667656124945647224601206084937612472516813501426629475669001908341140369777504431245574281973164400033638876548201 := rfl
  have hBridge19 : (q11EdgeS003G023082P05LogP4 * (q11EdgeS003G023082P05LogY ^ 2)) = q11EdgeS003G023082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P05LogY ^ 2) 4 q11EdgeS003G023082P05LogP4 q11EdgeS003G023082P05LogP5 q11EdgeS003G023082P05LogP4_exact hBridge19
theorem q11EdgeS003G023082P05LogP6_exact : (q11EdgeS003G023082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P05LogP6 := by
  have hBridge1 : q11EdgeS003G023082P05LogP6 = N3.frac (69249430526612047490963243505209322944869758042378558133948424835015788758435632221701729801458907043708910953029166631617671344241) (7255261564798490084724473582505480529308085456854025226484915467905458514797176861547833398287110515724262909413831295160709870714484616075030641) := rfl
  have hBridge2 : q11EdgeS003G023082P05LogP5 = N3.frac (10806378426339339800473419744127775595690722630096009765867343441234374635025402283303177404596975026011475049) (5214478667656124945647224601206084937612472516813501426629475669001908341140369777504431245574281973164400033638876548201) := rfl
  have hBridge3 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hInt4 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80051231453 : Int) * (80051231453 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1179562859229 * 1179562859229 := rfl
  have hBridge8 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P05LogY ^ 2) = (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) := pow_two q11EdgeS003G023082P05LogY
  have hBridge10 : (q11EdgeS003G023082P05LogY ^ 2) = N3.frac (6408199657141776491209) (1391368538872493670474441) := hBridge9.trans hBridge8
  have hInt11 : (5214478667656124945647224601206084937612472516813501426629475669001908341140369777504431245574281973164400033638876548201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7255261564798490084724473582505480529308085456854025226484915467905458514797176861547833398287110515724262909413831295160709870714484616075030641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10806378426339339800473419744127775595690722630096009765867343441234374635025402283303177404596975026011475049 : Int) * (6408199657141776491209 : Int) * (7255261564798490084724473582505480529308085456854025226484915467905458514797176861547833398287110515724262909413831295160709870714484616075030641 : Int) = (69249430526612047490963243505209322944869758042378558133948424835015788758435632221701729801458907043708910953029166631617671344241 : Int) * 5214478667656124945647224601206084937612472516813501426629475669001908341140369777504431245574281973164400033638876548201 * 1391368538872493670474441 := rfl
  have hBridge15 : (q11EdgeS003G023082P05LogP5 * (q11EdgeS003G023082P05LogY ^ 2)) = N3.frac (69249430526612047490963243505209322944869758042378558133948424835015788758435632221701729801458907043708910953029166631617671344241) (7255261564798490084724473582505480529308085456854025226484915467905458514797176861547833398287110515724262909413831295160709870714484616075030641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7255261564798490084724473582505480529308085456854025226484915467905458514797176861547833398287110515724262909413831295160709870714484616075030641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7255261564798490084724473582505480529308085456854025226484915467905458514797176861547833398287110515724262909413831295160709870714484616075030641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69249430526612047490963243505209322944869758042378558133948424835015788758435632221701729801458907043708910953029166631617671344241 : Int) * 7255261564798490084724473582505480529308085456854025226484915467905458514797176861547833398287110515724262909413831295160709870714484616075030641 = (69249430526612047490963243505209322944869758042378558133948424835015788758435632221701729801458907043708910953029166631617671344241 : Int) * 7255261564798490084724473582505480529308085456854025226484915467905458514797176861547833398287110515724262909413831295160709870714484616075030641 := rfl
  have hBridge19 : (q11EdgeS003G023082P05LogP5 * (q11EdgeS003G023082P05LogY ^ 2)) = q11EdgeS003G023082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P05LogY ^ 2) 5 q11EdgeS003G023082P05LogP5 q11EdgeS003G023082P05LogP6 q11EdgeS003G023082P05LogP5_exact hBridge19
def q11EdgeS003G023082P05LogPositive : QI := ⟨((911590215191 : Rat) / 1099511627776), ((911590215193 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082P05LogPositive_exact : logPos q11EdgeS003G023082P05LogArgument q11EdgeS003G023082P05LogK = q11EdgeS003G023082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082P05LogArgument q11EdgeS003G023082P05LogK q11EdgeS003G023082P05LogDown q11EdgeS003G023082P05LogUp q11EdgeS003G023082P05LogY q11EdgeS003G023082P05LogH0 q11EdgeS003G023082P05LogP6 q11EdgeS003G023082P05LogPositive
    q11EdgeS003G023082P05LogDown_exact q11EdgeS003G023082P05LogUp_exact q11EdgeS003G023082P05LogY_exact q11EdgeS003G023082P05LogH0_exact q11EdgeS003G023082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P05LogDown = N3.frac (629807045341) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G023082P05LogUp = N3.frac (1259614090683) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082P05LogY = N3.frac (80051231453) (1179562859229) := rfl
  have hBridge7 : q11EdgeS003G023082P05LogH0 = N3.frac (670221638158900491568408150272185502624772869444900044758577523457455648927971092311295777908541501002132516919127807820964) (669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795) := rfl
  have hBridge8 : q11EdgeS003G023082P05LogP6 = N3.frac (69249430526612047490963243505209322944869758042378558133948424835015788758435632221701729801458907043708910953029166631617671344241) (7255261564798490084724473582505480529308085456854025226484915467905458514797176861547833398287110515724262909413831295160709870714484616075030641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (629807045341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629807045340 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1179562859229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1179562859228 rfl
  have hInt15 : (0 : Int) * 1179562859229 ≤ (80051231453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80051231453 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G023082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (789353355381499265362404433466098183296677098060438491598061642997112254633391259499571403811704223368057182577688515314073451511952055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80051231453 : Int) * (670221638158900491568408150272185502624772869444900044758577523457455648927971092311295777908541501002132516919127807820964 : Int) * (789353355381499265362404433466098183296677098060438491598061642997112254633391259499571403811704223368057182577688515314073451511952055 : Int) = (53652067481066960042538115820210326618766831983488645113418948837336318950815325236304767043698339962377741558470538626764492749580692 : Int) * 1179562859229 * 669191429015869368024727157154780900326933972991066016417449377521911570446347454779735343182032853222764670983655823685795 := rfl
  have hBridge21 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogH0) = N3.frac (53652067481066960042538115820210326618766831983488645113418948837336318950815325236304767043698339962377741558470538626764492749580692) (789353355381499265362404433466098183296677098060438491598061642997112254633391259499571403811704223368057182577688515314073451511952055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789353355381499265362404433466098183296677098060438491598061642997112254633391259499571403811704223368057182577688515314073451511952055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (789353355381499265362404433466098183296677098060438491598061642997112254633391259499571403811704223368057182577688515314073451511952055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (53652067481066960042538115820210326618766831983488645113418948837336318950815325236304767043698339962377741558470538626764492749580692 : Int) * (789353355381499265362404433466098183296677098060438491598061642997112254633391259499571403811704223368057182577688515314073451511952055 : Int) = (107304134962133920085076231640420653237533663966977290226837897674672637901630650472609534087396679924755483116941077253528985499161384 : Int) * 1 * 789353355381499265362404433466098183296677098060438491598061642997112254633391259499571403811704223368057182577688515314073451511952055 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogH0)) = N3.frac (107304134962133920085076231640420653237533663966977290226837897674672637901630650472609534087396679924755483116941077253528985499161384) (789353355381499265362404433466098183296677098060438491598061642997112254633391259499571403811704223368057182577688515314073451511952055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7255261564798490084724473582505480529308085456854025226484915467905458514797176861547833398287110515724262909413831295160709870714484616075030641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8558037075827975621559606515652041446713233614514606711430241186560931029570401743824563029833683630984424321196693062919207166161300406842597478491744635789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80051231453 : Int) * (69249430526612047490963243505209322944869758042378558133948424835015788758435632221701729801458907043708910953029166631617671344241 : Int) * (8558037075827975621559606515652041446713233614514606711430241186560931029570401743824563029833683630984424321196693062919207166161300406842597478491744635789 : Int) = (5543502191074264689637326531751110522273192559990554139825121133232622244810886301181829781867054704824354018259504629487330596582721929612173 : Int) * 1179562859229 * 7255261564798490084724473582505480529308085456854025226484915467905458514797176861547833398287110515724262909413831295160709870714484616075030641 := rfl
  have hBridge31 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogP6) = N3.frac (5543502191074264689637326531751110522273192559990554139825121133232622244810886301181829781867054704824354018259504629487330596582721929612173) (8558037075827975621559606515652041446713233614514606711430241186560931029570401743824563029833683630984424321196693062919207166161300406842597478491744635789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1179562859229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (80051231453 : Int) * (80051231453 : Int) * (1391368538872493670474441 : Int) = (6408199657141776491209 : Int) * 1179562859229 * 1179562859229 := rfl
  have hBridge36 : (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) = N3.frac (6408199657141776491209) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G023082P05LogY ^ 2) = (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogY) := pow_two q11EdgeS003G023082P05LogY
  have hBridge38 : (q11EdgeS003G023082P05LogY ^ 2) = N3.frac (6408199657141776491209) (1391368538872493670474441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1391368538872493670474441 - (6408199657141776491209 : Int) * 1) * (1391368538872493670474441 : Int) = (1384960339215351893983232 : Int) * 1 * 1391368538872493670474441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G023082P05LogY ^ 2)) = N3.frac (1384960339215351893983232) (1391368538872493670474441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8558037075827975621559606515652041446713233614514606711430241186560931029570401743824563029833683630984424321196693062919207166161300406842597478491744635789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1391368538872493670474441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8518621486986525483023311825875395036923437524617092299598861653641915271058541888927004313259864384857324996819552443818903636008032900711503636725894217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1384960339215351893983232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5543502191074264689637326531751110522273192559990554139825121133232622244810886301181829781867054704824354018259504629487330596582721929612173 : Int) * 1391368538872493670474441 * (8518621486986525483023311825875395036923437524617092299598861653641915271058541888927004313259864384857324996819552443818903636008032900711503636725894217728 : Int) = (5543502191074264689637326531751110522273192559990554139825121133232622244810886301181829781867054704824354018259504629487330596582721929612173 : Int) * 8558037075827975621559606515652041446713233614514606711430241186560931029570401743824563029833683630984424321196693062919207166161300406842597478491744635789 * (1384960339215351893983232 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogP6) / ((1 : Rat) - (q11EdgeS003G023082P05LogY ^ 2))) = N3.frac (5543502191074264689637326531751110522273192559990554139825121133232622244810886301181829781867054704824354018259504629487330596582721929612173) (8518621486986525483023311825875395036923437524617092299598861653641915271058541888927004313259864384857324996819552443818903636008032900711503636725894217728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8518621486986525483023311825875395036923437524617092299598861653641915271058541888927004313259864384857324996819552443818903636008032900711503636725894217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4259310743493262741511655912937697518461718762308546149799430826820957635529270944463502156629932192428662498409776221909451818004016450355751818362947108864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5543502191074264689637326531751110522273192559990554139825121133232622244810886301181829781867054704824354018259504629487330596582721929612173 : Int) * (4259310743493262741511655912937697518461718762308546149799430826820957635529270944463502156629932192428662498409776221909451818004016450355751818362947108864 : Int) = (5543502191074264689637326531751110522273192559990554139825121133232622244810886301181829781867054704824354018259504629487330596582721929612173 : Int) * 1 * 8518621486986525483023311825875395036923437524617092299598861653641915271058541888927004313259864384857324996819552443818903636008032900711503636725894217728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogP6) / ((1 : Rat) - (q11EdgeS003G023082P05LogY ^ 2)))) = N3.frac (5543502191074264689637326531751110522273192559990554139825121133232622244810886301181829781867054704824354018259504629487330596582721929612173) (4259310743493262741511655912937697518461718762308546149799430826820957635529270944463502156629932192428662498409776221909451818004016450355751818362947108864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G023082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G023082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G023082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G023082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1259614090683 : Int) * 549755813888 - (629807045341 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G023082P05LogUp - q11EdgeS003G023082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1259614090682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (629807045341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1259614090682 : Int) = (1 : Int) * 1099511627776 * (629807045341 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G023082P05LogUp - q11EdgeS003G023082P05LogDown) / q11EdgeS003G023082P05LogDown) = N3.frac (1) (1259614090682) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (789353355381499265362404433466098183296677098060438491598061642997112254633391259499571403811704223368057182577688515314073451511952055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4259310743493262741511655912937697518461718762308546149799430826820957635529270944463502156629932192428662498409776221909451818004016450355751818362947108864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((107304134962133920085076231640420653237533663966977290226837897674672637901630650472609534087396679924755483116941077253528985499161384 : Int) * 4259310743493262741511655912937697518461718762308546149799430826820957635529270944463502156629932192428662498409776221909451818004016450355751818362947108864 - (5543502191074264689637326531751110522273192559990554139825121133232622244810886301181829781867054704824354018259504629487330596582721929612173 : Int) * 789353355381499265362404433466098183296677098060438491598061642997112254633391259499571403811704223368057182577688515314073451511952055) * (1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640 : Int) = (222917956734548207982787389683814879714210516548784653203500328770907493320806652738264616838334360491210333593855483988521985943648975119877727792874136183027 : Int) * 789353355381499265362404433466098183296677098060438491598061642997112254633391259499571403811704223368057182577688515314073451511952055 * 4259310743493262741511655912937697518461718762308546149799430826820957635529270944463502156629932192428662498409776221909451818004016450355751818362947108864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogP6) / ((1 : Rat) - (q11EdgeS003G023082P05LogY ^ 2))))) = N3.frac (222917956734548207982787389683814879714210516548784653203500328770907493320806652738264616838334360491210333593855483988521985943648975119877727792874136183027) (1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G023082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (156386817574015250728796723030186991177345440243605639235761725266081685035588199006886323004009618195060259045387634795678992264895089472481198317502464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((222917956734548207982787389683814879714210516548784653203500328770907493320806652738264616838334360491210333593855483988521985943648975119877727792874136183027 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640) * (156386817574015250728796723030186991177345440243605639235761725266081685035588199006886323004009618195060259045387634795678992264895089472481198317502464000000000000000000000 : Int) = (129658194678521004848922367542342582510607754870237394238574353558743177593385617793350401936825190234140856364437595729435166602636923930187241338405337304689801297028575363 : Int) * 1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogP6) / ((1 : Rat) - (q11EdgeS003G023082P05LogY ^ 2))))) + ((q11EdgeS003G023082P05LogK : Rat) * L2.lo)) = N3.frac (129658194678521004848922367542342582510607754870237394238574353558743177593385617793350401936825190234140856364437595729435166602636923930187241338405337304689801297028575363) (156386817574015250728796723030186991177345440243605639235761725266081685035588199006886323004009618195060259045387634795678992264895089472481198317502464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (789353355381499265362404433466098183296677098060438491598061642997112254633391259499571403811704223368057182577688515314073451511952055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4259310743493262741511655912937697518461718762308546149799430826820957635529270944463502156629932192428662498409776221909451818004016450355751818362947108864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((107304134962133920085076231640420653237533663966977290226837897674672637901630650472609534087396679924755483116941077253528985499161384 : Int) * 4259310743493262741511655912937697518461718762308546149799430826820957635529270944463502156629932192428662498409776221909451818004016450355751818362947108864 + (5543502191074264689637326531751110522273192559990554139825121133232622244810886301181829781867054704824354018259504629487330596582721929612173 : Int) * 789353355381499265362404433466098183296677098060438491598061642997112254633391259499571403811704223368057182577688515314073451511952055) * (1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640 : Int) = (222917956734552476479474516867625900455639964903886803561771521497595158664079241857393121220786270500142371225978198741116045762213680364437096488759937556237 : Int) * 789353355381499265362404433466098183296677098060438491598061642997112254633391259499571403811704223368057182577688515314073451511952055 * 4259310743493262741511655912937697518461718762308546149799430826820957635529270944463502156629932192428662498409776221909451818004016450355751818362947108864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogP6) / ((1 : Rat) - (q11EdgeS003G023082P05LogY ^ 2))))) = N3.frac (222917956734552476479474516867625900455639964903886803561771521497595158664079241857393121220786270500142371225978198741116045762213680364437096488759937556237) (1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1259614090682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((222917956734552476479474516867625900455639964903886803561771521497595158664079241857393121220786270500142371225978198741116045762213680364437096488759937556237 : Int) * 1259614090682 + (1 : Int) * 1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640) * (1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640 : Int) = (222917956735854331268473456367726848665430287958728752336801960545083124949006457686932157353569467366211393708432298416084009852792396771266796007228414975757 : Int) * 1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640 * 1259614090682 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogP6) / ((1 : Rat) - (q11EdgeS003G023082P05LogY ^ 2))))) + ((q11EdgeS003G023082P05LogUp - q11EdgeS003G023082P05LogDown) / q11EdgeS003G023082P05LogDown)) = N3.frac (222917956735854331268473456367726848665430287958728752336801960545083124949006457686932157353569467366211393708432298416084009852792396771266796007228414975757) (1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G023082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (156386817574015250728796723030186991177345440243605639235761725266081685035588199006886323004009618195060259045387634795678992264895089472481198317502464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((222917956735854331268473456367726848665430287958728752336801960545083124949006457686932157353569467366211393708432298416084009852792396771266796007228414975757 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640) * (156386817574015250728796723030186991177345440243605639235761725266081685035588199006886323004009618195060259045387634795678992264895089472481198317502464000000000000000000000 : Int) = (129658194678645566472240648841948607739747250618416363877199440676669243219136406083087493879127310079399522254642915927651324417714818665220677843178079111303433923568734077 : Int) * 1639834636244906155481987526481013544607761723488790267672780868326068689678769313618448330302523894085035061887763845435138949931546333386964450069734636912640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogP6) / ((1 : Rat) - (q11EdgeS003G023082P05LogY ^ 2))))) + ((q11EdgeS003G023082P05LogUp - q11EdgeS003G023082P05LogDown) / q11EdgeS003G023082P05LogDown)) + ((q11EdgeS003G023082P05LogK : Rat) * L2.hi)) = N3.frac (129658194678645566472240648841948607739747250618416363877199440676669243219136406083087493879127310079399522254642915927651324417714818665220677843178079111303433923568734077) (156386817574015250728796723030186991177345440243605639235761725266081685035588199006886323004009618195060259045387634795678992264895089472481198317502464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (156386817574015250728796723030186991177345440243605639235761725266081685035588199006886323004009618195060259045387634795678992264895089472481198317502464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (911590215191 : Int) * 156386817574015250728796723030186991177345440243605639235761725266081685035588199006886323004009618195060259045387634795678992264895089472481198317502464000000000000000000000 ≤ (129658194678521004848922367542342582510607754870237394238574353558743177593385617793350401936825190234140856364437595729435166602636923930187241338405337304689801297028575363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145908083866196968353056624152773028612412862130387652871824637462340044886453944202666625632340993732272119839554232609336917143326861503390984533089278841884969358420082688 rfl
  have hInt114 : (129658194678521004848922367542342582510607754870237394238574353558743177593385617793350401936825190234140856364437595729435166602636923930187241338405337304689801297028575363 : Int) * 1099511627776 < ((911590215191 : Int)+1) * 156386817574015250728796723030186991177345440243605639235761725266081685035588199006886323004009618195060259045387634795678992264895089472481198317502464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10478733707818282375740098877413962564932578113217986363937087803741640149134254804219697371668624462788139205833402186342075121568227969090213784413185158115030641579917311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogP6) / ((1 : Rat) - (q11EdgeS003G023082P05LogY ^ 2))))) + ((q11EdgeS003G023082P05LogK : Rat) * L2.lo))) = N3.frac (911590215191) 1099511627776 := root129_rdn_cert (911590215191 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (156386817574015250728796723030186991177345440243605639235761725266081685035588199006886323004009618195060259045387634795678992264895089472481198317502464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((911590215193 : Int)-1) * 156386817574015250728796723030186991177345440243605639235761725266081685035588199006886323004009618195060259045387634795678992264895089472481198317502464000000000000000000000 < (129658194678645566472240648841948607739747250618416363877199440676669243219136406083087493879127310079399522254642915927651324417714818665220677843178079111303433923568734077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126478219505286147892741448311076395287157317021934033256759797584907614414854821760957566464120344246991566790105248574457561230225757180727122959909026361517176021950922751 rfl
  have hInt118 : (129658194678645566472240648841948607739747250618416363877199440676669243219136406083087493879127310079399522254642915927651324417714818665220677843178079111303433923568734077 : Int) * 1099511627776 ≤ (911590215193 : Int) * 156386817574015250728796723030186991177345440243605639235761725266081685035588199006886323004009618195060259045387634795678992264895089472481198317502464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29908598068729102836055274719110595890188123221671605979001927681174070620733377245928756539889273948068692255282386221221431034669332291754075357593437638482823978049077248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogP6) / ((1 : Rat) - (q11EdgeS003G023082P05LogY ^ 2))))) + ((q11EdgeS003G023082P05LogUp - q11EdgeS003G023082P05LogDown) / q11EdgeS003G023082P05LogDown)) + ((q11EdgeS003G023082P05LogK : Rat) * L2.hi))) = N3.frac (911590215193) 1099511627776 := root129_rup_cert (911590215193 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G023082P05LogPositive.lo = N3.frac (911590215191) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G023082P05LogPositive.hi = N3.frac (911590215193) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (911590215191 : Int) * 1099511627776 = (911590215191 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogP6) / ((1 : Rat) - (q11EdgeS003G023082P05LogY ^ 2))))) + ((q11EdgeS003G023082P05LogK : Rat) * L2.lo))) = q11EdgeS003G023082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (911590215193 : Int) * 1099511627776 = (911590215193 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P05LogY * q11EdgeS003G023082P05LogP6) / ((1 : Rat) - (q11EdgeS003G023082P05LogY ^ 2))))) + ((q11EdgeS003G023082P05LogUp - q11EdgeS003G023082P05LogDown) / q11EdgeS003G023082P05LogDown)) + ((q11EdgeS003G023082P05LogK : Rat) * L2.hi))) = q11EdgeS003G023082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G023082P05LogValue : QI := ⟨((911590215191 : Rat) / 1099511627776), ((911590215193 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082P05LogValue_exact : logI q11EdgeS003G023082P05LogArgument = q11EdgeS003G023082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082P05LogArgument q11EdgeS003G023082P05LogK q11EdgeS003G023082P05LogPositive q11EdgeS003G023082P05LogValue q11EdgeS003G023082P05LogK_exact q11EdgeS003G023082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P05LogArgument = N3.frac (14943740639455040217959985944570269509680009) (6522162905724260910143119438311276006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6522162905724260910143119438311276006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6522162905724260910143119438311276006249999 rfl
  have hInt7 : (0 : Int) * 6522162905724260910143119438311276006250000 < (14943740639455040217959985944570269509680009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14943740639455040217959985944570269509680008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P05LogPositive.lo = N3.frac (911590215191) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G023082P05LogPositive.hi = N3.frac (911590215193) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G023082P05LogValue.lo = N3.frac (911590215191) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G023082P05LogValue.hi = N3.frac (911590215193) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (911590215191 : Int) * 1099511627776 = (911590215191 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G023082P05LogPositive.lo = q11EdgeS003G023082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (911590215193 : Int) * 1099511627776 = (911590215193 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G023082P05LogPositive.hi = q11EdgeS003G023082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082P05AtanMagnitude : Rat := ((290253104152421670769 : Rat) / 64634637425000000000)
def q11EdgeS003G023082P05AtanReduced : Rat := ((64634637425000000000 : Rat) / 290253104152421670769)
def q11EdgeS003G023082P05AtanRatio : Rat := ((-1865562026613039457 : Rat) / 72096885531452157828)
def q11EdgeS003G023082P05AtanDown : Rat := ((-7112675969 : Rat) / 274877906944)
def q11EdgeS003G023082P05AtanUp : Rat := ((-28450703875 : Rat) / 1099511627776)
def q11EdgeS003G023082P05AtanIndex : Nat := 1
theorem q11EdgeS003G023082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082P05AtanArgument = q11EdgeS003G023082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082P05AtanArgument = N3.frac (290253104152421670769) (64634637425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (64634637425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64634637424999999999 rfl
  have hInt5 : (0 : Int) * 64634637425000000000 ≤ (290253104152421670769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290253104152421670769 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082P05AtanMagnitude = N3.frac (290253104152421670769) (64634637425000000000) := rfl
  have hInt8 : (64634637425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64634637425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (290253104152421670769 : Int) * 64634637425000000000 = (290253104152421670769 : Int) * 64634637425000000000 := rfl
  have hBridge11 : q11EdgeS003G023082P05AtanArgument = q11EdgeS003G023082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082P05AtanMagnitude = q11EdgeS003G023082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G023082P05AtanMagnitude = N3.frac (290253104152421670769) (64634637425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (64634637425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64634637424999999999 rfl
  have hInt5 : (1 : Int) * 64634637425000000000 < (290253104152421670769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225618466727421670768 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (64634637425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (290253104152421670769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (290253104152421670769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 64634637425000000000 * (290253104152421670769 : Int) = (64634637425000000000 : Int) * 1 * (290253104152421670769 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082P05AtanMagnitude) = N3.frac (64634637425000000000) (290253104152421670769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082P05AtanReduced = N3.frac (64634637425000000000) (290253104152421670769) := rfl
  have hInt14 : (290253104152421670769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (290253104152421670769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (64634637425000000000 : Int) * 290253104152421670769 = (64634637425000000000 : Int) * 290253104152421670769 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082P05AtanMagnitude) = q11EdgeS003G023082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082P05AtanIndex_exact : atIdx q11EdgeS003G023082P05AtanReduced = q11EdgeS003G023082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G023082P05AtanReduced = N3.frac (64634637425000000000) (290253104152421670769) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (290253104152421670769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290253104152421670768 rfl
  have hInt12 : (1 : Int) * 290253104152421670769 ≤ (64634637425000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226823995247578329231 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G023082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (290253104152421670769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290253104152421670768 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (64634637425000000000 : Int) * 8 < (3 : Int) * 290253104152421670769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353682213057265012306 rfl
  have hBridge25 : q11EdgeS003G023082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G023082P05AtanIndex]
theorem q11EdgeS003G023082P05AtanRatio_exact : (q11EdgeS003G023082P05AtanReduced - (q11EdgeS003G023082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082P05AtanReduced * ((q11EdgeS003G023082P05AtanIndex : Rat) / 4)) = q11EdgeS003G023082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G023082P05AtanReduced = N3.frac (64634637425000000000) (290253104152421670769) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G023082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G023082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G023082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (290253104152421670769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1161012416609686683076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((64634637425000000000 : Int) * 4 - (1 : Int) * 290253104152421670769) * (1161012416609686683076 : Int) = (-31714554452421670769 : Int) * 290253104152421670769 * 4 := rfl
  have hBridge16 : (q11EdgeS003G023082P05AtanReduced - ((q11EdgeS003G023082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-31714554452421670769) (1161012416609686683076) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (290253104152421670769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (290253104152421670769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64634637425000000000 : Int) * (1 : Int) * (290253104152421670769 : Int) = (16158659356250000000 : Int) * 290253104152421670769 * 4 := rfl
  have hBridge22 : (q11EdgeS003G023082P05AtanReduced * ((q11EdgeS003G023082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (16158659356250000000) (290253104152421670769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (290253104152421670769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (290253104152421670769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 290253104152421670769 + (16158659356250000000 : Int) * 1) * (290253104152421670769 : Int) = (306411763508671670769 : Int) * 1 * 290253104152421670769 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082P05AtanReduced * ((q11EdgeS003G023082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (306411763508671670769) (290253104152421670769) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1161012416609686683076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (290253104152421670769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72096885531452157828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306411763508671670769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-31714554452421670769 : Int) * 290253104152421670769 * (72096885531452157828 : Int) = (-1865562026613039457 : Int) * 1161012416609686683076 * (306411763508671670769 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082P05AtanReduced - ((q11EdgeS003G023082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P05AtanReduced * ((q11EdgeS003G023082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1865562026613039457) (72096885531452157828) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082P05AtanRatio = N3.frac (-1865562026613039457) (72096885531452157828) := rfl
  have hInt35 : (72096885531452157828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (72096885531452157828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1865562026613039457 : Int) * 72096885531452157828 = (-1865562026613039457 : Int) * 72096885531452157828 := rfl
  have hBridge38 : ((q11EdgeS003G023082P05AtanReduced - ((q11EdgeS003G023082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P05AtanReduced * ((q11EdgeS003G023082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082P05AtanDown_exact : rdn q11EdgeS003G023082P05AtanRatio = q11EdgeS003G023082P05AtanDown := by
  have hBridge1 : q11EdgeS003G023082P05AtanRatio = N3.frac (-1865562026613039457) (72096885531452157828) := rfl
  have hInt2 : 0 < (72096885531452157828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-28450703876 : Int) * 72096885531452157828 ≤ (-1865562026613039457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38817781192658183696 rfl
  have hInt4 : (-1865562026613039457 : Int) * 1099511627776 < ((-28450703876 : Int)+1) * 72096885531452157828 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33279104338793974131 rfl
  have hBridge5 : (rdn q11EdgeS003G023082P05AtanRatio) = N3.frac (-28450703876) 1099511627776 := root129_rdn_cert (-28450703876 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-28450703876 : Int) * 274877906944 = (-7112675969 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082P05AtanRatio) = q11EdgeS003G023082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082P05AtanUp_exact : rup q11EdgeS003G023082P05AtanRatio = q11EdgeS003G023082P05AtanUp := by
  have hBridge1 : q11EdgeS003G023082P05AtanRatio = N3.frac (-1865562026613039457) (72096885531452157828) := rfl
  have hInt2 : 0 < (72096885531452157828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-28450703875 : Int)-1) * 72096885531452157828 < (-1865562026613039457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38817781192658183695 rfl
  have hInt4 : (-1865562026613039457 : Int) * 1099511627776 ≤ (-28450703875 : Int) * 72096885531452157828 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33279104338793974132 rfl
  have hBridge5 : (rup q11EdgeS003G023082P05AtanRatio) = N3.frac (-28450703875) 1099511627776 := root129_rup_cert (-28450703875 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P05AtanUp = N3.frac (-28450703875) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-28450703875 : Int) * 1099511627776 = (-28450703875 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082P05AtanRatio) = q11EdgeS003G023082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082P05AtanH0 : Rat := ((1218727613451676615649558363462504315958219168028635634491765665496060058907783977104820716808079667400376685511162579 : Rat) / (495 * 2 ^ 380))
def q11EdgeS003G023082P05AtanH1 : Rat := ((5375615579946435888522700659682646862476247057065986341272102423090529264157294985275760116781 : Rat) / (495 * 2 ^ 304))
def q11EdgeS003G023082P05AtanH2 : Rat := ((42684142539002092344410751809043710656127178334395421295825735256849619 : Rat) / (495 * 2 ^ 228))
def q11EdgeS003G023082P05AtanH3 : Rat := ((564895916254798132416739154514227653631902070335 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G023082P05AtanH4 : Rat := ((830681189550097646809847 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G023082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P05AtanP1 : Rat := ((50590159439990088961 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G023082P05AtanP2 : Rat := ((2559364232163618311513547981908694059521 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G023082P05AtanP3 : Rat := ((129478644570165260588053801449384543070271171666977019047681 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G023082P05AtanP4 : Rat := ((6550345272878467532402787928488333759636302591935611339115131648010754690749441 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G023082P05AtanP5 : Rat := ((331383011741907059479657443468758245285067207451171063838901943659983226344488544418713589351020801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G023082P05AtanP6 : Rat := ((16764719399727185918784122002866388083157319117819708267113798157275069721612493930900596551564041346632623488151477761 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G023082P05AtanH6_exact : hsum (-q11EdgeS003G023082P05AtanDown ^ 2) 6 0 = q11EdgeS003G023082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7112675969 : Int) * (-7112675969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50590159439990088961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05AtanDown ^ 2) = (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) := pow_two q11EdgeS003G023082P05AtanDown
  have hBridge8 : (q11EdgeS003G023082P05AtanDown ^ 2) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P05AtanDown ^ 2)) = N3.frac (-50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082P05AtanH5_exact : hsum (-q11EdgeS003G023082P05AtanDown ^ 2) 5 1 = q11EdgeS003G023082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7112675969 : Int) * (-7112675969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50590159439990088961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05AtanDown ^ 2) = (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) := pow_two q11EdgeS003G023082P05AtanDown
  have hBridge8 : (q11EdgeS003G023082P05AtanDown ^ 2) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P05AtanDown ^ 2)) = N3.frac (-50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-50590159439990088961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH6)) = q11EdgeS003G023082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P05AtanDown ^ 2) 5 0 q11EdgeS003G023082P05AtanH6 q11EdgeS003G023082P05AtanH5 q11EdgeS003G023082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_db370d13d0c58798 : q11EdgeS003G023082P05AtanH4 = N3.frac (830681189550097646809847) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P05AtanH4_exact : hsum (-q11EdgeS003G023082P05AtanDown ^ 2) 4 2 = q11EdgeS003G023082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7112675969 : Int) * (-7112675969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50590159439990088961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05AtanDown ^ 2) = (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) := pow_two q11EdgeS003G023082P05AtanDown
  have hBridge8 : (q11EdgeS003G023082P05AtanDown ^ 2) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P05AtanDown ^ 2)) = N3.frac (-50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P05AtanH4 = N3.frac (830681189550097646809847) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_db370d13d0c58798
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-50590159439990088961 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-50590159439990088961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH5) = N3.frac (-50590159439990088961) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-50590159439990088961 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830681189550097646809847 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH5)) = N3.frac (830681189550097646809847) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830681189550097646809847 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830681189550097646809847 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH5)) = q11EdgeS003G023082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P05AtanDown ^ 2) 4 1 q11EdgeS003G023082P05AtanH5 q11EdgeS003G023082P05AtanH4 q11EdgeS003G023082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a6087334e5cc68ff : q11EdgeS003G023082P05AtanH3 = N3.frac (564895916254798132416739154514227653631902070335) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P05AtanH3_exact : hsum (-q11EdgeS003G023082P05AtanDown ^ 2) 3 3 = q11EdgeS003G023082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7112675969 : Int) * (-7112675969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50590159439990088961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05AtanDown ^ 2) = (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) := pow_two q11EdgeS003G023082P05AtanDown
  have hBridge8 : (q11EdgeS003G023082P05AtanDown ^ 2) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P05AtanDown ^ 2)) = N3.frac (-50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P05AtanH3 = N3.frac (564895916254798132416739154514227653631902070335) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a6087334e5cc68ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P05AtanH4 = N3.frac (830681189550097646809847) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_db370d13d0c58798
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-50590159439990088961 : Int) * (830681189550097646809847 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-42024293823140068906012769681774339380798967 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH4) = N3.frac (-42024293823140068906012769681774339380798967) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-42024293823140068906012769681774339380798967 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564895916254798132416739154514227653631902070335 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH4)) = N3.frac (564895916254798132416739154514227653631902070335) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564895916254798132416739154514227653631902070335 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564895916254798132416739154514227653631902070335 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH4)) = q11EdgeS003G023082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P05AtanDown ^ 2) 3 2 q11EdgeS003G023082P05AtanH4 q11EdgeS003G023082P05AtanH3 q11EdgeS003G023082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bcdee67c895712b7 : q11EdgeS003G023082P05AtanH2 = N3.frac (42684142539002092344410751809043710656127178334395421295825735256849619) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P05AtanH2_exact : hsum (-q11EdgeS003G023082P05AtanDown ^ 2) 2 4 = q11EdgeS003G023082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7112675969 : Int) * (-7112675969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50590159439990088961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05AtanDown ^ 2) = (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) := pow_two q11EdgeS003G023082P05AtanDown
  have hBridge8 : (q11EdgeS003G023082P05AtanDown ^ 2) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P05AtanDown ^ 2)) = N3.frac (-50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P05AtanH2 = N3.frac (42684142539002092344410751809043710656127178334395421295825735256849619) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bcdee67c895712b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P05AtanH3 = N3.frac (564895916254798132416739154514227653631902070335) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a6087334e5cc68ff
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-50590159439990088961 : Int) * (564895916254798132416739154514227653631902070335 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-4082596352904218068360017759076866182811686181769102848476675581705 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH3) = N3.frac (-4082596352904218068360017759076866182811686181769102848476675581705) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-4082596352904218068360017759076866182811686181769102848476675581705 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42684142539002092344410751809043710656127178334395421295825735256849619 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH3)) = N3.frac (42684142539002092344410751809043710656127178334395421295825735256849619) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42684142539002092344410751809043710656127178334395421295825735256849619 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42684142539002092344410751809043710656127178334395421295825735256849619 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH3)) = q11EdgeS003G023082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P05AtanDown ^ 2) 2 3 q11EdgeS003G023082P05AtanH3 q11EdgeS003G023082P05AtanH2 q11EdgeS003G023082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7fa99a83e114f664 : q11EdgeS003G023082P05AtanH1 = N3.frac (5375615579946435888522700659682646862476247057065986341272102423090529264157294985275760116781) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P05AtanH1_exact : hsum (-q11EdgeS003G023082P05AtanDown ^ 2) 1 5 = q11EdgeS003G023082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7112675969 : Int) * (-7112675969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50590159439990088961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05AtanDown ^ 2) = (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) := pow_two q11EdgeS003G023082P05AtanDown
  have hBridge8 : (q11EdgeS003G023082P05AtanDown ^ 2) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P05AtanDown ^ 2)) = N3.frac (-50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P05AtanH1 = N3.frac (5375615579946435888522700659682646862476247057065986341272102423090529264157294985275760116781) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7fa99a83e114f664
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P05AtanH2 = N3.frac (42684142539002092344410751809043710656127178334395421295825735256849619) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bcdee67c895712b7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-50590159439990088961 : Int) * (42684142539002092344410751809043710656127178334395421295825735256849619 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-2159397576607379225995957718111482699629502212085360407308363205037367217913919048408955859 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH2) = N3.frac (-2159397576607379225995957718111482699629502212085360407308363205037367217913919048408955859) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-2159397576607379225995957718111482699629502212085360407308363205037367217913919048408955859 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5375615579946435888522700659682646862476247057065986341272102423090529264157294985275760116781 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH2)) = N3.frac (5375615579946435888522700659682646862476247057065986341272102423090529264157294985275760116781) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5375615579946435888522700659682646862476247057065986341272102423090529264157294985275760116781 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5375615579946435888522700659682646862476247057065986341272102423090529264157294985275760116781 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH2)) = q11EdgeS003G023082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P05AtanDown ^ 2) 1 4 q11EdgeS003G023082P05AtanH2 q11EdgeS003G023082P05AtanH1 q11EdgeS003G023082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c7af3a0463b725f6 : q11EdgeS003G023082P05AtanH0 = N3.frac (1218727613451676615649558363462504315958219168028635634491765665496060058907783977104820716808079667400376685511162579) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P05AtanH0_exact : hsum (-q11EdgeS003G023082P05AtanDown ^ 2) 0 6 = q11EdgeS003G023082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7112675969 : Int) * (-7112675969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50590159439990088961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P05AtanDown ^ 2) = (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) := pow_two q11EdgeS003G023082P05AtanDown
  have hBridge8 : (q11EdgeS003G023082P05AtanDown ^ 2) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P05AtanDown ^ 2)) = N3.frac (-50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P05AtanH0 = N3.frac (1218727613451676615649558363462504315958219168028635634491765665496060058907783977104820716808079667400376685511162579) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c7af3a0463b725f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P05AtanH1 = N3.frac (5375615579946435888522700659682646862476247057065986341272102423090529264157294985275760116781) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7fa99a83e114f664
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-50590159439990088961 : Int) * (5375615579946435888522700659682646862476247057065986341272102423090529264157294985275760116781 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-271953249277584980324439635688736136435265651389121797884661697791958397910976185808145452422410237078367938954541 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH1) = N3.frac (-271953249277584980324439635688736136435265651389121797884661697791958397910976185808145452422410237078367938954541) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-271953249277584980324439635688736136435265651389121797884661697791958397910976185808145452422410237078367938954541 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1218727613451676615649558363462504315958219168028635634491765665496060058907783977104820716808079667400376685511162579 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH1)) = N3.frac (1218727613451676615649558363462504315958219168028635634491765665496060058907783977104820716808079667400376685511162579) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1218727613451676615649558363462504315958219168028635634491765665496060058907783977104820716808079667400376685511162579 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1218727613451676615649558363462504315958219168028635634491765665496060058907783977104820716808079667400376685511162579 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P05AtanDown ^ 2)) * q11EdgeS003G023082P05AtanH1)) = q11EdgeS003G023082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P05AtanDown ^ 2) 0 5 q11EdgeS003G023082P05AtanH1 q11EdgeS003G023082P05AtanH0 q11EdgeS003G023082P05AtanH1_exact hBridge33
theorem q11EdgeS003G023082P05AtanP0_exact : (q11EdgeS003G023082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G023082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3cf35bad2205a717 : q11EdgeS003G023082P05AtanP1 = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P05AtanP1_exact : (q11EdgeS003G023082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G023082P05AtanP1 = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3cf35bad2205a717
  have hBridge2 : q11EdgeS003G023082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7112675969 : Int) * (-7112675969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50590159439990088961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P05AtanDown ^ 2) = (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) := pow_two q11EdgeS003G023082P05AtanDown
  have hBridge10 : (q11EdgeS003G023082P05AtanDown ^ 2) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (50590159439990088961 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50590159439990088961 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P05AtanP0 * (q11EdgeS003G023082P05AtanDown ^ 2)) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50590159439990088961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (50590159439990088961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P05AtanP0 * (q11EdgeS003G023082P05AtanDown ^ 2)) = q11EdgeS003G023082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P05AtanDown ^ 2) 0 q11EdgeS003G023082P05AtanP0 q11EdgeS003G023082P05AtanP1 q11EdgeS003G023082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dae1aeb3676a0d7f : q11EdgeS003G023082P05AtanP2 = N3.frac (2559364232163618311513547981908694059521) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P05AtanP2_exact : (q11EdgeS003G023082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G023082P05AtanP2 = N3.frac (2559364232163618311513547981908694059521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_dae1aeb3676a0d7f
  have hBridge2 : q11EdgeS003G023082P05AtanP1 = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3cf35bad2205a717
  have hBridge3 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7112675969 : Int) * (-7112675969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50590159439990088961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P05AtanDown ^ 2) = (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) := pow_two q11EdgeS003G023082P05AtanDown
  have hBridge10 : (q11EdgeS003G023082P05AtanDown ^ 2) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50590159439990088961 : Int) * (50590159439990088961 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2559364232163618311513547981908694059521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P05AtanP1 * (q11EdgeS003G023082P05AtanDown ^ 2)) = N3.frac (2559364232163618311513547981908694059521) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2559364232163618311513547981908694059521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2559364232163618311513547981908694059521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P05AtanP1 * (q11EdgeS003G023082P05AtanDown ^ 2)) = q11EdgeS003G023082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P05AtanDown ^ 2) 1 q11EdgeS003G023082P05AtanP1 q11EdgeS003G023082P05AtanP2 q11EdgeS003G023082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d43e49dff16cff9b : q11EdgeS003G023082P05AtanP3 = N3.frac (129478644570165260588053801449384543070271171666977019047681) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P05AtanP3_exact : (q11EdgeS003G023082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G023082P05AtanP3 = N3.frac (129478644570165260588053801449384543070271171666977019047681) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d43e49dff16cff9b
  have hBridge2 : q11EdgeS003G023082P05AtanP2 = N3.frac (2559364232163618311513547981908694059521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_dae1aeb3676a0d7f
  have hBridge3 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7112675969 : Int) * (-7112675969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50590159439990088961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P05AtanDown ^ 2) = (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) := pow_two q11EdgeS003G023082P05AtanDown
  have hBridge10 : (q11EdgeS003G023082P05AtanDown ^ 2) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2559364232163618311513547981908694059521 : Int) * (50590159439990088961 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (129478644570165260588053801449384543070271171666977019047681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P05AtanP2 * (q11EdgeS003G023082P05AtanDown ^ 2)) = N3.frac (129478644570165260588053801449384543070271171666977019047681) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129478644570165260588053801449384543070271171666977019047681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (129478644570165260588053801449384543070271171666977019047681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P05AtanP2 * (q11EdgeS003G023082P05AtanDown ^ 2)) = q11EdgeS003G023082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P05AtanDown ^ 2) 2 q11EdgeS003G023082P05AtanP2 q11EdgeS003G023082P05AtanP3 q11EdgeS003G023082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f4c1439916ed01ce : q11EdgeS003G023082P05AtanP4 = N3.frac (6550345272878467532402787928488333759636302591935611339115131648010754690749441) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P05AtanP4_exact : (q11EdgeS003G023082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G023082P05AtanP4 = N3.frac (6550345272878467532402787928488333759636302591935611339115131648010754690749441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f4c1439916ed01ce
  have hBridge2 : q11EdgeS003G023082P05AtanP3 = N3.frac (129478644570165260588053801449384543070271171666977019047681) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d43e49dff16cff9b
  have hBridge3 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7112675969 : Int) * (-7112675969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50590159439990088961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P05AtanDown ^ 2) = (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) := pow_two q11EdgeS003G023082P05AtanDown
  have hBridge10 : (q11EdgeS003G023082P05AtanDown ^ 2) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129478644570165260588053801449384543070271171666977019047681 : Int) * (50590159439990088961 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (6550345272878467532402787928488333759636302591935611339115131648010754690749441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P05AtanP3 * (q11EdgeS003G023082P05AtanDown ^ 2)) = N3.frac (6550345272878467532402787928488333759636302591935611339115131648010754690749441) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6550345272878467532402787928488333759636302591935611339115131648010754690749441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (6550345272878467532402787928488333759636302591935611339115131648010754690749441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P05AtanP3 * (q11EdgeS003G023082P05AtanDown ^ 2)) = q11EdgeS003G023082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P05AtanDown ^ 2) 3 q11EdgeS003G023082P05AtanP3 q11EdgeS003G023082P05AtanP4 q11EdgeS003G023082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_be34a60a89b67ffc : q11EdgeS003G023082P05AtanP5 = N3.frac (331383011741907059479657443468758245285067207451171063838901943659983226344488544418713589351020801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P05AtanP5_exact : (q11EdgeS003G023082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G023082P05AtanP5 = N3.frac (331383011741907059479657443468758245285067207451171063838901943659983226344488544418713589351020801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_be34a60a89b67ffc
  have hBridge2 : q11EdgeS003G023082P05AtanP4 = N3.frac (6550345272878467532402787928488333759636302591935611339115131648010754690749441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f4c1439916ed01ce
  have hBridge3 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7112675969 : Int) * (-7112675969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50590159439990088961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P05AtanDown ^ 2) = (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) := pow_two q11EdgeS003G023082P05AtanDown
  have hBridge10 : (q11EdgeS003G023082P05AtanDown ^ 2) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6550345272878467532402787928488333759636302591935611339115131648010754690749441 : Int) * (50590159439990088961 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (331383011741907059479657443468758245285067207451171063838901943659983226344488544418713589351020801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P05AtanP4 * (q11EdgeS003G023082P05AtanDown ^ 2)) = N3.frac (331383011741907059479657443468758245285067207451171063838901943659983226344488544418713589351020801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (331383011741907059479657443468758245285067207451171063838901943659983226344488544418713589351020801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (331383011741907059479657443468758245285067207451171063838901943659983226344488544418713589351020801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P05AtanP4 * (q11EdgeS003G023082P05AtanDown ^ 2)) = q11EdgeS003G023082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P05AtanDown ^ 2) 4 q11EdgeS003G023082P05AtanP4 q11EdgeS003G023082P05AtanP5 q11EdgeS003G023082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8921b5c7bbb28dec : q11EdgeS003G023082P05AtanP6 = N3.frac (16764719399727185918784122002866388083157319117819708267113798157275069721612493930900596551564041346632623488151477761) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P05AtanP6_exact : (q11EdgeS003G023082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G023082P05AtanP6 = N3.frac (16764719399727185918784122002866388083157319117819708267113798157275069721612493930900596551564041346632623488151477761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8921b5c7bbb28dec
  have hBridge2 : q11EdgeS003G023082P05AtanP5 = N3.frac (331383011741907059479657443468758245285067207451171063838901943659983226344488544418713589351020801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_be34a60a89b67ffc
  have hBridge3 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7112675969 : Int) * (-7112675969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50590159439990088961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P05AtanDown ^ 2) = (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanDown) := pow_two q11EdgeS003G023082P05AtanDown
  have hBridge10 : (q11EdgeS003G023082P05AtanDown ^ 2) = N3.frac (50590159439990088961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (331383011741907059479657443468758245285067207451171063838901943659983226344488544418713589351020801 : Int) * (50590159439990088961 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (16764719399727185918784122002866388083157319117819708267113798157275069721612493930900596551564041346632623488151477761 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P05AtanP5 * (q11EdgeS003G023082P05AtanDown ^ 2)) = N3.frac (16764719399727185918784122002866388083157319117819708267113798157275069721612493930900596551564041346632623488151477761) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16764719399727185918784122002866388083157319117819708267113798157275069721612493930900596551564041346632623488151477761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (16764719399727185918784122002866388083157319117819708267113798157275069721612493930900596551564041346632623488151477761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P05AtanP5 * (q11EdgeS003G023082P05AtanDown ^ 2)) = q11EdgeS003G023082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P05AtanDown ^ 2) 5 q11EdgeS003G023082P05AtanP5 q11EdgeS003G023082P05AtanP6 q11EdgeS003G023082P05AtanP5_exact hBridge19
def q11EdgeS003G023082P05AtanSeries : QI := ⟨((-8514569566660379224610973516369903428295632946845142183872509790399703947671730123843681480278948771446052496301668642436911534875632152679497618016623 : Rat) / (6435 * 2 ^ 494)), ((-8514569566361037964279021177932616927418911459251072137326512693490952310561745603736908477313894670662745840037251117550377774601441289963291358934673 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS003G023082P05AtanShifted : QI := ⟨((6877428143846381957861256888888351476436653040163142627005785526173678006423552292825543705387432508456443182871423713495362691963215404607167370736551242149308901313 : Rat) / (613689422607421875 * 2 ^ 494)), ((6877428143874929365105959297773725667725571187554509114848542031983006485915753157966444785384095280115756790220159505082104604748790069271027314294812554706464299071 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G023082P05AtanPositive : QI := ⟨((42427050745106108392062897024705093346894853862048319928266882921785538805730926764138726954032127955284214954619161985636169033780076561110965085352199679333108262849 : Rat) / (613689422607421875 * 2 ^ 494)), ((42427050745134655799464540464225494178878620276421866300308797467032750795815148527992044183554612537611295513321128799366766308298200066543045401750275211546091608127 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G023082P05AtanValue : QI := ⟨((743098147083 : Rat) / 549755813888), ((185774536771 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_e951cc1dc902b475 : q11EdgeS003G023082P05AtanSeries.lo = N3.frac (-8514569566660379224610973516369903428295632946845142183872509790399703947671730123843681480278948771446052496301668642436911534875632152679497618016623) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a386bf98db9e1b76 : q11EdgeS003G023082P05AtanSeries.hi = N3.frac (-8514569566361037964279021177932616927418911459251072137326512693490952310561745603736908477313894670662745840037251117550377774601441289963291358934673) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P05AtanSeries_exact : atser q11EdgeS003G023082P05AtanRatio = q11EdgeS003G023082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082P05AtanRatio q11EdgeS003G023082P05AtanDown q11EdgeS003G023082P05AtanUp q11EdgeS003G023082P05AtanH0 q11EdgeS003G023082P05AtanP6 q11EdgeS003G023082P05AtanSeries
    q11EdgeS003G023082P05AtanDown_exact q11EdgeS003G023082P05AtanUp_exact q11EdgeS003G023082P05AtanH0_exact q11EdgeS003G023082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P05AtanDown = N3.frac (-7112675969) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G023082P05AtanUp = N3.frac (-28450703875) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082P05AtanH0 = N3.frac (1218727613451676615649558363462504315958219168028635634491765665496060058907783977104820716808079667400376685511162579) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c7af3a0463b725f6
  have hBridge7 : q11EdgeS003G023082P05AtanP6 = N3.frac (16764719399727185918784122002866388083157319117819708267113798157275069721612493930900596551564041346632623488151477761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8921b5c7bbb28dec
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7112675969 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7112675968 rfl
  have hBridge11 : q11EdgeS003G023082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-7112675969 : Int) * (1218727613451676615649558363462504315958219168028635634491765665496060058907783977104820716808079667400376685511162579 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (-8668414608954461406889863097262722080674808684472449781306649177353118845174119480996704506494182635356171952583116556905364051 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanH0) = N3.frac (-8668414608954461406889863097262722080674808684472449781306649177353118845174119480996704506494182635356171952583116556905364051) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G023082P05AtanDown) = N3.frac (7112675969) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7112675969) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7112675969 : Int) * (16764719399727185918784122002866388083157319117819708267113798157275069721612493930900596551564041346632623488151477761 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (119242016801467660440531010268551907636901037335780518666090945141566870931712705512475019620073826250716260155599972102502625409 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G023082P05AtanDown) * q11EdgeS003G023082P05AtanP6) = N3.frac (119242016801467660440531010268551907636901037335780518666090945141566870931712705512475019620073826250716260155599972102502625409) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (119242016801467660440531010268551907636901037335780518666090945141566870931712705512475019620073826250716260155599972102502625409 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (119242016801467660440531010268551907636901037335780518666090945141566870931712705512475019620073826250716260155599972102502625409 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G023082P05AtanDown) * q11EdgeS003G023082P05AtanP6) / (13 : Rat)) = N3.frac (119242016801467660440531010268551907636901037335780518666090945141566870931712705512475019620073826250716260155599972102502625409) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-8668414608954461406889863097262722080674808684472449781306649177353118845174119480996704506494182635356171952583116556905364051 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (119242016801467660440531010268551907636901037335780518666090945141566870931712705512475019620073826250716260155599972102502625409 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-8514569566660379224610973516369903428295632946845142183872509790399703947671730123843681480278948771446052496301668642436911534875632152679497618016623 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanH0) - (((-q11EdgeS003G023082P05AtanDown) * q11EdgeS003G023082P05AtanP6) / (13 : Rat))) = N3.frac (-8514569566660379224610973516369903428295632946845142183872509790399703947671730123843681480278948771446052496301668642436911534875632152679497618016623) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-8668414608954461406889863097262722080674808684472449781306649177353118845174119480996704506494182635356171952583116556905364051 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (119242016801467660440531010268551907636901037335780518666090945141566870931712705512475019620073826250716260155599972102502625409 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-8514569566660379224492923919736450444459507246679275795311977763437281234192300088153530278056553192988702226877795554448702437321588180298020018861713 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanH0) + (((-q11EdgeS003G023082P05AtanDown) * q11EdgeS003G023082P05AtanP6) / (13 : Rat))) = N3.frac (-8514569566660379224492923919736450444459507246679275795311977763437281234192300088153530278056553192988702226877795554448702437321588180298020018861713) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-28450703875 : Int) * 274877906944 - (-7112675969 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G023082P05AtanUp - q11EdgeS003G023082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-8514569566660379224492923919736450444459507246679275795311977763437281234192300088153530278056553192988702226877795554448702437321588180298020018861713 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-8514569566361037964279021177932616927418911459251072137326512693490952310561745603736908477313894670662745840037251117550377774601441289963291358934673 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanH0) + (((-q11EdgeS003G023082P05AtanDown) * q11EdgeS003G023082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P05AtanUp - q11EdgeS003G023082P05AtanDown)) = N3.frac (-8514569566361037964279021177932616927418911459251072137326512693490952310561745603736908477313894670662745840037251117550377774601441289963291358934673) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G023082P05AtanSeries.lo = N3.frac (-8514569566660379224610973516369903428295632946845142183872509790399703947671730123843681480278948771446052496301668642436911534875632152679497618016623) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e951cc1dc902b475
  have hBridge53 : q11EdgeS003G023082P05AtanSeries.hi = N3.frac (-8514569566361037964279021177932616927418911459251072137326512693490952310561745603736908477313894670662745840037251117550377774601441289963291358934673) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a386bf98db9e1b76
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-8514569566660379224610973516369903428295632946845142183872509790399703947671730123843681480278948771446052496301668642436911534875632152679497618016623 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-8514569566660379224610973516369903428295632946845142183872509790399703947671730123843681480278948771446052496301668642436911534875632152679497618016623 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanH0) - (((-q11EdgeS003G023082P05AtanDown) * q11EdgeS003G023082P05AtanP6) / (13 : Rat))) = q11EdgeS003G023082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-8514569566361037964279021177932616927418911459251072137326512693490952310561745603736908477313894670662745840037251117550377774601441289963291358934673 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-8514569566361037964279021177932616927418911459251072137326512693490952310561745603736908477313894670662745840037251117550377774601441289963291358934673 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G023082P05AtanDown * q11EdgeS003G023082P05AtanH0) + (((-q11EdgeS003G023082P05AtanDown) * q11EdgeS003G023082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P05AtanUp - q11EdgeS003G023082P05AtanDown)) = q11EdgeS003G023082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_70d980c646b5864f : q11EdgeS003G023082P05AtanShifted.lo = N3.frac (6877428143846381957861256888888351476436653040163142627005785526173678006423552292825543705387432508456443182871423713495362691963215404607167370736551242149308901313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2b8475f0222e218 : q11EdgeS003G023082P05AtanShifted.hi = N3.frac (6877428143874929365105959297773725667725571187554509114848542031983006485915753157966444785384095280115756790220159505082104604748790069271027314294812554706464299071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P05AtanShifted_exact : atanS q11EdgeS003G023082P05AtanReduced = q11EdgeS003G023082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082P05AtanReduced q11EdgeS003G023082P05AtanRatio q11EdgeS003G023082P05AtanIndex q11EdgeS003G023082P05AtanSeries q11EdgeS003G023082P05AtanShifted
    q11EdgeS003G023082P05AtanIndex_exact q11EdgeS003G023082P05AtanRatio_exact q11EdgeS003G023082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G023082P05AtanSeries.lo = N3.frac (-8514569566660379224610973516369903428295632946845142183872509790399703947671730123843681480278948771446052496301668642436911534875632152679497618016623) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e951cc1dc902b475
  have hBridge9 : q11EdgeS003G023082P05AtanSeries.hi = N3.frac (-8514569566361037964279021177932616927418911459251072137326512693490952310561745603736908477313894670662745840037251117550377774601441289963291358934673) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a386bf98db9e1b76
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-8514569566660379224610973516369903428295632946845142183872509790399703947671730123843681480278948771446052496301668642436911534875632152679497618016623 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (6877428143846381957861256888888351476436653040163142627005785526173678006423552292825543705387432508456443182871423713495362691963215404607167370736551242149308901313 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G023082P05AtanSeries.lo) = N3.frac (6877428143846381957861256888888351476436653040163142627005785526173678006423552292825543705387432508456443182871423713495362691963215404607167370736551242149308901313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-8514569566361037964279021177932616927418911459251072137326512693490952310561745603736908477313894670662745840037251117550377774601441289963291358934673 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (6877428143874929365105959297773725667725571187554509114848542031983006485915753157966444785384095280115756790220159505082104604748790069271027314294812554706464299071 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G023082P05AtanSeries.hi) = N3.frac (6877428143874929365105959297773725667725571187554509114848542031983006485915753157966444785384095280115756790220159505082104604748790069271027314294812554706464299071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G023082P05AtanShifted.lo = N3.frac (6877428143846381957861256888888351476436653040163142627005785526173678006423552292825543705387432508456443182871423713495362691963215404607167370736551242149308901313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_70d980c646b5864f
  have hBridge21 : q11EdgeS003G023082P05AtanShifted.hi = N3.frac (6877428143874929365105959297773725667725571187554509114848542031983006485915753157966444785384095280115756790220159505082104604748790069271027314294812554706464299071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d2b8475f0222e218
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (6877428143846381957861256888888351476436653040163142627005785526173678006423552292825543705387432508456443182871423713495362691963215404607167370736551242149308901313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (6877428143846381957861256888888351476436653040163142627005785526173678006423552292825543705387432508456443182871423713495362691963215404607167370736551242149308901313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G023082P05AtanSeries.lo) = q11EdgeS003G023082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (6877428143874929365105959297773725667725571187554509114848542031983006485915753157966444785384095280115756790220159505082104604748790069271027314294812554706464299071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (6877428143874929365105959297773725667725571187554509114848542031983006485915753157966444785384095280115756790220159505082104604748790069271027314294812554706464299071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G023082P05AtanSeries.hi) = q11EdgeS003G023082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G023082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b2706b2fe0565747 : q11EdgeS003G023082P05AtanPositive.lo = N3.frac (42427050745106108392062897024705093346894853862048319928266882921785538805730926764138726954032127955284214954619161985636169033780076561110965085352199679333108262849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6cedb9535cfda9bf : q11EdgeS003G023082P05AtanPositive.hi = N3.frac (42427050745134655799464540464225494178878620276421866300308797467032750795815148527992044183554612537611295513321128799366766308298200066543045401750275211546091608127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G023082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P05AtanPositive_exact : atanP q11EdgeS003G023082P05AtanMagnitude = q11EdgeS003G023082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082P05AtanMagnitude q11EdgeS003G023082P05AtanReduced q11EdgeS003G023082P05AtanShifted q11EdgeS003G023082P05AtanPositive
    q11EdgeS003G023082P05AtanReduced_exact q11EdgeS003G023082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P05AtanMagnitude = N3.frac (290253104152421670769) (64634637425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64634637425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64634637424999999999 rfl
  have hInt7 : (1 : Int) * 64634637425000000000 < (290253104152421670769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225618466727421670768 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082P05AtanShifted.lo = N3.frac (6877428143846381957861256888888351476436653040163142627005785526173678006423552292825543705387432508456443182871423713495362691963215404607167370736551242149308901313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_70d980c646b5864f
  have hBridge24 : q11EdgeS003G023082P05AtanShifted.hi = N3.frac (6877428143874929365105959297773725667725571187554509114848542031983006485915753157966444785384095280115756790220159505082104604748790069271027314294812554706464299071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d2b8475f0222e218
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (6877428143874929365105959297773725667725571187554509114848542031983006485915753157966444785384095280115756790220159505082104604748790069271027314294812554706464299071 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (42427050745106108392062897024705093346894853862048319928266882921785538805730926764138726954032127955284214954619161985636169033780076561110965085352199679333108262849 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P05AtanShifted.hi) = N3.frac (42427050745106108392062897024705093346894853862048319928266882921785538805730926764138726954032127955284214954619161985636169033780076561110965085352199679333108262849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (6877428143846381957861256888888351476436653040163142627005785526173678006423552292825543705387432508456443182871423713495362691963215404607167370736551242149308901313 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (42427050745134655799464540464225494178878620276421866300308797467032750795815148527992044183554612537611295513321128799366766308298200066543045401750275211546091608127 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P05AtanShifted.lo) = N3.frac (42427050745134655799464540464225494178878620276421866300308797467032750795815148527992044183554612537611295513321128799366766308298200066543045401750275211546091608127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082P05AtanPositive.lo = N3.frac (42427050745106108392062897024705093346894853862048319928266882921785538805730926764138726954032127955284214954619161985636169033780076561110965085352199679333108262849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b2706b2fe0565747
  have hBridge46 : q11EdgeS003G023082P05AtanPositive.hi = N3.frac (42427050745134655799464540464225494178878620276421866300308797467032750795815148527992044183554612537611295513321128799366766308298200066543045401750275211546091608127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6cedb9535cfda9bf
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (42427050745106108392062897024705093346894853862048319928266882921785538805730926764138726954032127955284214954619161985636169033780076561110965085352199679333108262849 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (42427050745106108392062897024705093346894853862048319928266882921785538805730926764138726954032127955284214954619161985636169033780076561110965085352199679333108262849 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P05AtanShifted.hi) = q11EdgeS003G023082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (42427050745134655799464540464225494178878620276421866300308797467032750795815148527992044183554612537611295513321128799366766308298200066543045401750275211546091608127 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (42427050745134655799464540464225494178878620276421866300308797467032750795815148527992044183554612537611295513321128799366766308298200066543045401750275211546091608127 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P05AtanShifted.lo) = q11EdgeS003G023082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082P05AtanValue_exact : atanI q11EdgeS003G023082P05AtanArgument = q11EdgeS003G023082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082P05AtanArgument q11EdgeS003G023082P05AtanMagnitude q11EdgeS003G023082P05AtanPositive q11EdgeS003G023082P05AtanValue
    q11EdgeS003G023082P05AtanMagnitude_exact q11EdgeS003G023082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P05AtanArgument = N3.frac (290253104152421670769) (64634637425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64634637425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64634637424999999999 rfl
  have hInt7 : (0 : Int) * 64634637425000000000 ≤ (290253104152421670769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290253104152421670769 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P05AtanPositive.lo = N3.frac (42427050745106108392062897024705093346894853862048319928266882921785538805730926764138726954032127955284214954619161985636169033780076561110965085352199679333108262849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b2706b2fe0565747
  have hBridge10 : q11EdgeS003G023082P05AtanPositive.hi = N3.frac (42427050745134655799464540464225494178878620276421866300308797467032750795815148527992044183554612537611295513321128799366766308298200066543045401750275211546091608127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6cedb9535cfda9bf
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1486196294166 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (42427050745106108392062897024705093346894853862048319928266882921785538805730926764138726954032127955284214954619161985636169033780076561110965085352199679333108262849 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12716688524269578891140420766449222988678155442766316842488185208963695884950310368362542582437094506897490722176813761270951624499246214313810021731092214739657293824 rfl
  have hInt13 : (42427050745106108392062897024705093346894853862048319928266882921785538805730926764138726954032127955284214954619161985636169033780076561110965085352199679333108262849 : Int) * 1099511627776 < ((1486196294166 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18671517602735749247829232629986753851153452444810385275915994533519534020214051765190847688209109921873581624332954392373122943463597716851779482268907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS003G023082P05AtanPositive.lo) = N3.frac (1486196294166) 1099511627776 := root129_rdn_cert (1486196294166 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1486196294168 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (42427050745134655799464540464225494178878620276421866300308797467032750795815148527992044183554612537611295513321128799366766308298200066543045401750275211546091608127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12716688778229859556798094904468939624063442392814373268336865009727508888312653364382778618102717222409471393328242049757978527170209175965354135025933702531280535551 rfl
  have hInt17 : (42427050745134655799464540464225494178878620276421866300308797467032750795815148527992044183554612537611295513321128799366766308298200066543045401750275211546091608127 : Int) * 1099511627776 ≤ (1486196294168 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18671517348775468582171558491967037215768165494762328850067314732755721016851708769170611652543487206361600953181526103886096040792634755200235368974066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS003G023082P05AtanPositive.hi) = N3.frac (1486196294168) 1099511627776 := root129_rup_cert (1486196294168 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082P05AtanValue.lo = N3.frac (743098147083) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G023082P05AtanValue.hi = N3.frac (185774536771) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1486196294166 : Int) * 549755813888 = (743098147083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082P05AtanPositive.lo) = q11EdgeS003G023082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1486196294168 : Int) * 137438953472 = (185774536771 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082P05AtanPositive.hi) = q11EdgeS003G023082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082P05 : EV := ⟨⟨((-231053368565 : Rat) / 549755813888), ((-462106737127 : Rat) / 1099511627776)⟩, ⟨((911590215191 : Rat) / 2199023255552), ((911590215193 : Rat) / 2199023255552)⟩, ⟨((743098147083 : Rat) / 549755813888), ((185774536771 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G023082P05AtU_exact : edge q11EdgeS003G023082P05U q11EdgeS003G023082Y = q11EdgeS003G023082P05 := by
  refine q11Edge082_exact q11EdgeS003G023082P05U q11EdgeS003G023082Y q11EdgeS003G023082P05LogArgument q11EdgeS003G023082P05AtanArgument q11EdgeS003G023082P05LogValue q11EdgeS003G023082P05AtanValue q11EdgeS003G023082P05
    q11EdgeS003G023082P05LogArgument_exact q11EdgeS003G023082P05AtanArgument_exact q11EdgeS003G023082P05LogValue_exact q11EdgeS003G023082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P05U = N3.frac (3773290353981481719997) (2553852561469487202500) := rfl
  have hBridge5 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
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
  have hInt17 : 0 < (2553852561469487202500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2553852561469487202499 rfl
  have hInt18 : (0 : Int) * 2553852561469487202500 ≤ (3773290353981481719997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3773290353981481719997 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082P05LogValue.lo = N3.frac (911590215191) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G023082P05LogValue.hi = N3.frac (911590215193) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (911590215191 : Int) * (2199023255552 : Int) = (911590215191 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P05LogValue.lo) = N3.frac (911590215191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (911590215193 : Int) * (2199023255552 : Int) = (911590215193 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P05LogValue.hi) = N3.frac (911590215193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082P05AtanValue.lo = N3.frac (743098147083) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G023082P05AtanValue.hi = N3.frac (185774536771) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((911590215191 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1287433040361 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1287433040361) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3773290353981481719997 : Int) * (-1287433040361 : Int) * (5615981173922445945153551073280000 : Int) = (-4857858672591212932267481401798917 : Int) * 2553852561469487202500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4857858672591212932267481401798917) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (743098147083 : Int) * (4387485292126910894651211776 : Int) = (1951213846883397946739296875 : Int) * 1021541024587794881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082P05AtanValue.lo) = N3.frac (1951213846883397946739296875) (4387485292126910894651211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4857858672591212932267481401798917 : Int) * 4387485292126910894651211776 + (1951213846883397946739296875 : Int) * 5615981173922445945153551073280000) * (5615981173922445945153551073280000 : Int) = (-2360304948580463560441181401798917 : Int) * 5615981173922445945153551073280000 * 4387485292126910894651211776 := rfl
  have hBridge57 : ((q11EdgeS003G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P05AtanValue.lo)) = N3.frac (-2360304948580463560441181401798917) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((911590215193 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1287433040359 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1287433040359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3773290353981481719997 : Int) * (-1287433040359 : Int) * (5615981173922445945153551073280000 : Int) = (-4857858672583666351559518438358923 : Int) * 2553852561469487202500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4857858672583666351559518438358923) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1096871323031727723662802944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (185774536771 : Int) * (1096871323031727723662802944 : Int) = (487803461721505932221171875 : Int) * 1021541024587794881 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082P05AtanValue.hi) = N3.frac (487803461721505932221171875) (1096871323031727723662802944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1096871323031727723662802944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4857858672583666351559518438358923 : Int) * 1096871323031727723662802944 + (487803461721505932221171875 : Int) * 5615981173922445945153551073280000) * (5615981173922445945153551073280000 : Int) = (-2360304948569555978587118438358923 : Int) * 5615981173922445945153551073280000 * 1096871323031727723662802944 := rfl
  have hBridge77 : ((q11EdgeS003G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P05AtanValue.hi)) = N3.frac (-2360304948569555978587118438358923) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5615981173922445945153551073280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-462106737130 : Int) * 5615981173922445945153551073280000 ≤ (-2360304948580463560441181401798917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3355069530370499509805601582481408 rfl
  have hInt80 : (-2360304948580463560441181401798917 : Int) * 1099511627776 < ((-462106737130 : Int)+1) * 5615981173922445945153551073280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2260911643551946435347949490798591 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P05AtanValue.lo))) = N3.frac (-462106737130) 1099511627776 := root129_rdn_cert (-462106737130 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5615981173922445945153551073280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-462106737127 : Int)-1) * 5615981173922445945153551073280000 < (-2360304948569555978587118438358923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4116120261986336630600678875594751 rfl
  have hInt84 : (-2360304948569555978587118438358923 : Int) * 1099511627776 ≤ (-462106737127 : Int) * 5615981173922445945153551073280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1499860911936109314552872197685248 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P05AtanValue.hi))) = N3.frac (-462106737127) 1099511627776 := root129_rup_cert (-462106737127 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082P05.g.lo = N3.frac (-231053368565) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-462106737130 : Int) * 549755813888 = (-231053368565 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P05AtanValue.lo))) = q11EdgeS003G023082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082P05.g.hi = N3.frac (-462106737127) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-462106737127 : Int) * 1099511627776 = (-462106737127 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P05AtanValue.hi))) = q11EdgeS003G023082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082P05.l.lo = N3.frac (911590215191) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (911590215191 : Int) * 2199023255552 = (911590215191 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P05LogValue.lo) = q11EdgeS003G023082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082P05.l.hi = N3.frac (911590215193) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (911590215193 : Int) * 2199023255552 = (911590215193 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P05LogValue.hi) = q11EdgeS003G023082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082P05.a.lo = N3.frac (743098147083) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (743098147083 : Int) * 549755813888 = (743098147083 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G023082P05AtanValue.lo = q11EdgeS003G023082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082P05.a.hi = N3.frac (185774536771) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (185774536771 : Int) * 137438953472 = (185774536771 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G023082P05AtanValue.hi = q11EdgeS003G023082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082P05_exact : edge (q11EdgeS003G023082X - pinnedEdge 5) q11EdgeS003G023082Y = q11EdgeS003G023082P05 := by
  rw [q11EdgeS003G023082P05U_exact]
  exact q11EdgeS003G023082P05AtU_exact

end Li2Lean.P0.Q11Data
end
