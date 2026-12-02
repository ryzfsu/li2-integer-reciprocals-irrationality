/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G039.Coordinates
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
def q11EdgeS001G039082P03U : Rat := ((2223138269786705759391 : Rat) / 1254659094702391951250)
def q11EdgeS001G039082P03LogArgument : Rat := ((4972884714751244761346238670216969984690881 : Rat) / 1574169443919425734869788788180782376562500)
def q11EdgeS001G039082P03AtanArgument : Rat := ((741046089928901919797 : Rat) / 58253228962500000000)
theorem q11EdgeS001G039082P03U_exact : q11EdgeS001G039082X - pinnedEdge 3 = q11EdgeS001G039082P03U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254659094702391951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 32 - (20 : Int) * 5018636378809567805000) * (1254659094702391951250 : Int) = (2223138269786705759391 : Int) * 5018636378809567805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G039082X - pinnedEdge 3) = N3.frac (2223138269786705759391) (1254659094702391951250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082P03U = N3.frac (2223138269786705759391) (1254659094702391951250) := rfl
  have hInt9 : (1254659094702391951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254659094702391951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2223138269786705759391 : Int) * 1254659094702391951250 = (2223138269786705759391 : Int) * 1254659094702391951250 := rfl
  have hBridge12 : (q11EdgeS001G039082X - pinnedEdge 3) = q11EdgeS001G039082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082P03LogArgument_exact : q11EdgeS001G039082P03U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082P03LogArgument := by
  have hBridge1 : q11EdgeS001G039082P03U = N3.frac (2223138269786705759391) (1254659094702391951250) := rfl
  have hInt2 : (1254659094702391951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254659094702391951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1574169443919425734869788788180782376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223138269786705759391 : Int) * (2223138269786705759391 : Int) * (1574169443919425734869788788180782376562500 : Int) = (4942343766590227721908582420216969984690881 : Int) * 1254659094702391951250 * 1254659094702391951250 := rfl
  have hBridge6 : (q11EdgeS001G039082P03U * q11EdgeS001G039082P03U) = N3.frac (4942343766590227721908582420216969984690881) (1574169443919425734869788788180782376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03U ^ 2) = (q11EdgeS001G039082P03U * q11EdgeS001G039082P03U) := pow_two q11EdgeS001G039082P03U
  have hBridge8 : (q11EdgeS001G039082P03U ^ 2) = N3.frac (4942343766590227721908582420216969984690881) (1574169443919425734869788788180782376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt10 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139807749510000000 : Int) * (139807749510000000 : Int) * (1007468444108432470316664824435700721 : Int) = (19546206823050905240100000000000000 : Int) * 1003727275761913561 * 1003727275761913561 := rfl
  have hBridge14 : (q11EdgeS001G039082Y * q11EdgeS001G039082Y) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G039082Y ^ 2) = (q11EdgeS001G039082Y * q11EdgeS001G039082Y) := pow_two q11EdgeS001G039082Y
  have hBridge16 : (q11EdgeS001G039082Y ^ 2) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := hBridge15.trans hBridge14
  have hInt17 : (1574169443919425734869788788180782376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1574169443919425734869788788180782376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4942343766590227721908582420216969984690881 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 1574169443919425734869788788180782376562500) * (1574169443919425734869788788180782376562500 : Int) = (4972884714751244761346238670216969984690881 : Int) * 1574169443919425734869788788180782376562500 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082P03U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (4972884714751244761346238670216969984690881) (1574169443919425734869788788180782376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082P03LogArgument = N3.frac (4972884714751244761346238670216969984690881) (1574169443919425734869788788180782376562500) := rfl
  have hInt23 : (1574169443919425734869788788180782376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1574169443919425734869788788180782376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4972884714751244761346238670216969984690881 : Int) * 1574169443919425734869788788180782376562500 = (4972884714751244761346238670216969984690881 : Int) * 1574169443919425734869788788180782376562500 := rfl
  have hBridge26 : ((q11EdgeS001G039082P03U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082P03AtanArgument_exact : q11EdgeS001G039082P03U / q11EdgeS001G039082Y = q11EdgeS001G039082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G039082P03U = N3.frac (2223138269786705759391) (1254659094702391951250) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (1254659094702391951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58253228962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2223138269786705759391 : Int) * 1003727275761913561 * (58253228962500000000 : Int) = (741046089928901919797 : Int) * 1254659094702391951250 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082P03U / q11EdgeS001G039082Y) = N3.frac (741046089928901919797) (58253228962500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082P03AtanArgument = N3.frac (741046089928901919797) (58253228962500000000) := rfl
  have hInt10 : (58253228962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (58253228962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (741046089928901919797 : Int) * 58253228962500000000 = (741046089928901919797 : Int) * 58253228962500000000 := rfl
  have hBridge13 : (q11EdgeS001G039082P03U / q11EdgeS001G039082Y) = q11EdgeS001G039082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082P03LogK : Int := 2
def q11EdgeS001G039082P03LogDown : Rat := ((434176939193 : Rat) / 549755813888)
def q11EdgeS001G039082P03LogUp : Rat := ((868353878387 : Rat) / 1099511627776)
def q11EdgeS001G039082P03LogY : Rat := ((-115578874695 : Rat) / 983932753081)
theorem q11EdgeS001G039082P03LogK_exact : logRed q11EdgeS001G039082P03LogArgument = q11EdgeS001G039082P03LogK := by
  have hBridge1 : q11EdgeS001G039082P03LogArgument = N3.frac (4972884714751244761346238670216969984690881) (1574169443919425734869788788180782376562500) := rfl
  have hInt2 : (1574169443919425734869788788180782376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (681380177772680042535970453610673837321521 : Int) * 4972884714751244761346238670216969984690881 + (-2152516099247625748130528563898923870267964 : Int) * 1574169443919425734869788788180782376562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082P03LogArgument.num = (4972884714751244761346238670216969984690881 : Int) ∧ q11EdgeS001G039082P03LogArgument.den = (1574169443919425734869788788180782376562500 : Nat) := N3.canonical hInt2 (681380177772680042535970453610673837321521) (-2152516099247625748130528563898923870267964) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4972884714751244761346238670216969984690881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4972884714751244761346238670216969984690881 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4972884714751244761346238670216969984690881 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1574169443919425734869788788180782376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1574169443919425734869788788180782376562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1574169443919425734869788788180782376562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1574169443919425734869788788180782376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3148338887838851469739577576361564753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4972884714751244761346238670216969984690881 : Int) * 1 * (3148338887838851469739577576361564753125000 : Int) = (4972884714751244761346238670216969984690881 : Int) * 1574169443919425734869788788180782376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082P03LogArgument / pow2z (1 : Int)) = N3.frac (4972884714751244761346238670216969984690881) (3148338887838851469739577576361564753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3148338887838851469739577576361564753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3148338887838851469739577576361564753124999 rfl
  have hInt41 : (4 : Int) * 3148338887838851469739577576361564753125000 < (4972884714751244761346238670216969984690881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2325298592898328405080405705204650941572642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G039082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G039082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4972884714751244761346238670216969984690881 : Int) - (Nat.log2 1574169443919425734869788788180782376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G039082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G039082P03LogDown_exact : rdn (q11EdgeS001G039082P03LogArgument / pow2z q11EdgeS001G039082P03LogK) = q11EdgeS001G039082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G039082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P03LogArgument = N3.frac (4972884714751244761346238670216969984690881) (1574169443919425734869788788180782376562500) := rfl
  have hInt10 : (1574169443919425734869788788180782376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4972884714751244761346238670216969984690881 : Int) * 1 * (6296677775677702939479155152723129506250000 : Int) = (4972884714751244761346238670216969984690881 : Int) * 1574169443919425734869788788180782376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P03LogArgument / pow2z q11EdgeS001G039082P03LogK) = N3.frac (4972884714751244761346238670216969984690881) (6296677775677702939479155152723129506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6296677775677702939479155152723129506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (868353878386 : Int) * 6296677775677702939479155152723129506250000 ≤ (4972884714751244761346238670216969984690881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1865519429678513755492662966463641581010656 rfl
  have hInt18 : (4972884714751244761346238670216969984690881 : Int) * 1099511627776 < ((868353878386 : Int)+1) * 6296677775677702939479155152723129506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4431158345999189183986492186259487925239343 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082P03LogArgument / pow2z q11EdgeS001G039082P03LogK)) = N3.frac (868353878386) 1099511627776 := root129_rdn_cert (868353878386 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P03LogDown = N3.frac (434176939193) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868353878386 : Int) * 549755813888 = (434176939193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082P03LogArgument / pow2z q11EdgeS001G039082P03LogK)) = q11EdgeS001G039082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P03LogUp_exact : rup (q11EdgeS001G039082P03LogArgument / pow2z q11EdgeS001G039082P03LogK) = q11EdgeS001G039082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G039082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P03LogArgument = N3.frac (4972884714751244761346238670216969984690881) (1574169443919425734869788788180782376562500) := rfl
  have hInt10 : (1574169443919425734869788788180782376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4972884714751244761346238670216969984690881 : Int) * 1 * (6296677775677702939479155152723129506250000 : Int) = (4972884714751244761346238670216969984690881 : Int) * 1574169443919425734869788788180782376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P03LogArgument / pow2z q11EdgeS001G039082P03LogK) = N3.frac (4972884714751244761346238670216969984690881) (6296677775677702939479155152723129506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6296677775677702939479155152723129506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((868353878387 : Int)-1) * 6296677775677702939479155152723129506250000 < (4972884714751244761346238670216969984690881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1865519429678513755492662966463641581010655 rfl
  have hInt18 : (4972884714751244761346238670216969984690881 : Int) * 1099511627776 ≤ (868353878387 : Int) * 6296677775677702939479155152723129506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4431158345999189183986492186259487925239344 rfl
  have hBridge19 : (rup (q11EdgeS001G039082P03LogArgument / pow2z q11EdgeS001G039082P03LogK)) = N3.frac (868353878387) 1099511627776 := root129_rup_cert (868353878387 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P03LogUp = N3.frac (868353878387) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868353878387 : Int) * 1099511627776 = (868353878387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082P03LogArgument / pow2z q11EdgeS001G039082P03LogK)) = q11EdgeS001G039082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P03LogY_exact : logCoordinate q11EdgeS001G039082P03LogDown = q11EdgeS001G039082P03LogY := by
  have hBridge1 : q11EdgeS001G039082P03LogDown = N3.frac (434176939193) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((434176939193 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-115578874695 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082P03LogDown - (1 : Rat)) = N3.frac (-115578874695) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((434176939193 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (983932753081 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082P03LogDown + (1 : Rat)) = N3.frac (983932753081) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-115578874695 : Int) * 549755813888 * (983932753081 : Int) = (-115578874695 : Int) * 549755813888 * (983932753081 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082P03LogDown - (1 : Rat)) / (q11EdgeS001G039082P03LogDown + (1 : Rat))) = N3.frac (-115578874695) (983932753081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082P03LogDown = ((q11EdgeS001G039082P03LogDown - (1 : Rat)) / (q11EdgeS001G039082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082P03LogDown = N3.frac (-115578874695) (983932753081) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hInt23 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-115578874695 : Int) * 983932753081 = (-115578874695 : Int) * 983932753081 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082P03LogDown = q11EdgeS001G039082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082P03LogH0 : Rat := ((65789177585100978286852908267556826529920832840266756549860790733405607464047507074072198179581512253310302939185910866652 : Rat) / 65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677)
def q11EdgeS001G039082P03LogH1 : Rat := ((68207213823800912096699803373196084678077954454507093004060472172262580378270887933370272889893037 : Rat) / 202924890589832437132088233235817591239675258318274243537499144004534440131501969679226418742559271)
def q11EdgeS001G039082P03LogH2 : Rat := ((70564887730532700413190009207898065003278951159076266534233207019178338912 : Rat) / 349343956824488369681576221138871198517469677219354199524496608905897975185)
def q11EdgeS001G039082P03LogH3 : Rat := ((10421792894119472475428680988747080370412180252631 : Rat) / 72169283806471521288777502957069789726323571081517)
def q11EdgeS001G039082P03LogH4 : Rat := ((10769586574922979867005396 : Rat) / 95844242595970055384263539)
def q11EdgeS001G039082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P03LogP1 : Rat := ((13358476275762511343025 : Rat) / 968123662585556114992561)
def q11EdgeS001G039082P03LogP2 : Rat := ((178448888410109854996017122011991789216150625 : Rat) / 937263426058071705049058479961945321121085338721)
def q11EdgeS001G039082P03LogP3 : Rat := ((2383805242262644269670896166411773603470008120239401600089443140625 : Rat) / 907386900842826934237860314646418697447973187582738180583108075080254481)
def q11EdgeS001G039082P03LogP4 : Rat := ((31844005774803839331951092868854704873231326533829553287063265870607086421157342687890625 : Rat) / 878462729826114446459256420934275286751840945100754301028134822530452121781393808135179301915841)
def q11EdgeS001G039082P03LogP5 : Rat := ((425387395667961496105422054783849608088234459295417703645895592329876398021044275677310570005205518873056640625 : Rat) / 850460555444163764379977576598785282190160839748072091926587276706872035786470655674970981040126803049276314090763058801)
def q11EdgeS001G039082P03LogP6 : Rat := ((5682527433038864137714469805051138920792416421878270170627110919701119123782958848447188728080958974619489411957300075404863525390625 : Rat) / 823350987821150238899549108156867431442718862912029619909774375889633658516057121553438293532623284700447352420358621613368856858508931720579361)
theorem q11EdgeS001G039082P03LogH6_exact : hsum (q11EdgeS001G039082P03LogY ^ 2) 6 0 = q11EdgeS001G039082P03LogH6 := by
  have hBridge1 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hInt2 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115578874695 : Int) * (-115578874695 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 983932753081 * 983932753081 := rfl
  have hBridge6 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03LogY ^ 2) = (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) := pow_two q11EdgeS001G039082P03LogY
  have hBridge8 : (q11EdgeS001G039082P03LogY ^ 2) = N3.frac (13358476275762511343025) (968123662585556114992561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082P03LogH5_exact : hsum (q11EdgeS001G039082P03LogY ^ 2) 5 1 = q11EdgeS001G039082P03LogH5 := by
  have hBridge1 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hInt2 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115578874695 : Int) * (-115578874695 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 983932753081 * 983932753081 := rfl
  have hBridge6 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03LogY ^ 2) = (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) := pow_two q11EdgeS001G039082P03LogY
  have hBridge8 : (q11EdgeS001G039082P03LogY ^ 2) = N3.frac (13358476275762511343025) (968123662585556114992561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13358476275762511343025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 968123662585556114992561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH6)) = q11EdgeS001G039082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P03LogY ^ 2) 5 0 q11EdgeS001G039082P03LogH6 q11EdgeS001G039082P03LogH5 q11EdgeS001G039082P03LogH6_exact hBridge32
theorem q11EdgeS001G039082P03LogH4_exact : hsum (q11EdgeS001G039082P03LogY ^ 2) 4 2 = q11EdgeS001G039082P03LogH4 := by
  have hBridge1 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hInt2 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115578874695 : Int) * (-115578874695 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 983932753081 * 983932753081 := rfl
  have hBridge6 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03LogY ^ 2) = (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) := pow_two q11EdgeS001G039082P03LogY
  have hBridge8 : (q11EdgeS001G039082P03LogY ^ 2) = N3.frac (13358476275762511343025) (968123662585556114992561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P03LogH4 = N3.frac (10769586574922979867005396) (95844242595970055384263539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10649360288441117264918171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13358476275762511343025 : Int) * (1 : Int) * (10649360288441117264918171 : Int) = (13358476275762511343025 : Int) * 968123662585556114992561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH5) = N3.frac (13358476275762511343025) (10649360288441117264918171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10649360288441117264918171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95844242595970055384263539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10649360288441117264918171 + (13358476275762511343025 : Int) * 9) * (95844242595970055384263539 : Int) = (10769586574922979867005396 : Int) * 9 * 10649360288441117264918171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH5)) = N3.frac (10769586574922979867005396) (95844242595970055384263539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95844242595970055384263539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95844242595970055384263539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10769586574922979867005396 : Int) * 95844242595970055384263539 = (10769586574922979867005396 : Int) * 95844242595970055384263539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH5)) = q11EdgeS001G039082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P03LogY ^ 2) 4 1 q11EdgeS001G039082P03LogH5 q11EdgeS001G039082P03LogH4 q11EdgeS001G039082P03LogH5_exact hBridge32
theorem q11EdgeS001G039082P03LogH3_exact : hsum (q11EdgeS001G039082P03LogY ^ 2) 3 3 = q11EdgeS001G039082P03LogH3 := by
  have hBridge1 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hInt2 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115578874695 : Int) * (-115578874695 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 983932753081 * 983932753081 := rfl
  have hBridge6 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03LogY ^ 2) = (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) := pow_two q11EdgeS001G039082P03LogY
  have hBridge8 : (q11EdgeS001G039082P03LogY ^ 2) = N3.frac (13358476275762511343025) (968123662585556114992561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P03LogH3 = N3.frac (10421792894119472475428680988747080370412180252631) (72169283806471521288777502957069789726323571081517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P03LogH4 = N3.frac (10769586574922979867005396) (95844242595970055384263539) := rfl
  have hInt19 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95844242595970055384263539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10309897686638788755539643279581398532331938725931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13358476275762511343025 : Int) * (10769586574922979867005396 : Int) * (10309897686638788755539643279581398532331938725931 : Int) = (15985029640097674269862529880811691154320218100 : Int) * 968123662585556114992561 * 95844242595970055384263539 := rfl
  have hBridge23 : ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH4) = N3.frac (15985029640097674269862529880811691154320218100) (10309897686638788755539643279581398532331938725931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10309897686638788755539643279581398532331938725931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72169283806471521288777502957069789726323571081517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10309897686638788755539643279581398532331938725931 + (15985029640097674269862529880811691154320218100 : Int) * 7) * (72169283806471521288777502957069789726323571081517 : Int) = (10421792894119472475428680988747080370412180252631 : Int) * 7 * 10309897686638788755539643279581398532331938725931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH4)) = N3.frac (10421792894119472475428680988747080370412180252631) (72169283806471521288777502957069789726323571081517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72169283806471521288777502957069789726323571081517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72169283806471521288777502957069789726323571081517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10421792894119472475428680988747080370412180252631 : Int) * 72169283806471521288777502957069789726323571081517 = (10421792894119472475428680988747080370412180252631 : Int) * 72169283806471521288777502957069789726323571081517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH4)) = q11EdgeS001G039082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P03LogY ^ 2) 3 2 q11EdgeS001G039082P03LogH4 q11EdgeS001G039082P03LogH3 q11EdgeS001G039082P03LogH4_exact hBridge32
theorem q11EdgeS001G039082P03LogH2_exact : hsum (q11EdgeS001G039082P03LogY ^ 2) 2 4 = q11EdgeS001G039082P03LogH2 := by
  have hBridge1 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hInt2 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115578874695 : Int) * (-115578874695 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 983932753081 * 983932753081 := rfl
  have hBridge6 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03LogY ^ 2) = (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) := pow_two q11EdgeS001G039082P03LogY
  have hBridge8 : (q11EdgeS001G039082P03LogY ^ 2) = N3.frac (13358476275762511343025) (968123662585556114992561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P03LogH2 = N3.frac (70564887730532700413190009207898065003278951159076266534233207019178338912) (349343956824488369681576221138871198517469677219354199524496608905897975185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P03LogH3 = N3.frac (10421792894119472475428680988747080370412180252631) (72169283806471521288777502957069789726323571081517) := rfl
  have hInt19 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72169283806471521288777502957069789726323571081517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69868791364897673936315244227774239703493935443870839904899321781179595037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13358476275762511343025 : Int) * (10421792894119472475428680988747080370412180252631 : Int) * (69868791364897673936315244227774239703493935443870839904899321781179595037 : Int) = (139219273127005295374952996024765059957003143041085325866777047599748775 : Int) * 968123662585556114992561 * 72169283806471521288777502957069789726323571081517 := rfl
  have hBridge23 : ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH3) = N3.frac (139219273127005295374952996024765059957003143041085325866777047599748775) (69868791364897673936315244227774239703493935443870839904899321781179595037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69868791364897673936315244227774239703493935443870839904899321781179595037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (349343956824488369681576221138871198517469677219354199524496608905897975185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69868791364897673936315244227774239703493935443870839904899321781179595037 + (139219273127005295374952996024765059957003143041085325866777047599748775 : Int) * 5) * (349343956824488369681576221138871198517469677219354199524496608905897975185 : Int) = (70564887730532700413190009207898065003278951159076266534233207019178338912 : Int) * 5 * 69868791364897673936315244227774239703493935443870839904899321781179595037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH3)) = N3.frac (70564887730532700413190009207898065003278951159076266534233207019178338912) (349343956824488369681576221138871198517469677219354199524496608905897975185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (349343956824488369681576221138871198517469677219354199524496608905897975185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (349343956824488369681576221138871198517469677219354199524496608905897975185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70564887730532700413190009207898065003278951159076266534233207019178338912 : Int) * 349343956824488369681576221138871198517469677219354199524496608905897975185 = (70564887730532700413190009207898065003278951159076266534233207019178338912 : Int) * 349343956824488369681576221138871198517469677219354199524496608905897975185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH3)) = q11EdgeS001G039082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P03LogY ^ 2) 2 3 q11EdgeS001G039082P03LogH3 q11EdgeS001G039082P03LogH2 q11EdgeS001G039082P03LogH3_exact hBridge32
theorem q11EdgeS001G039082P03LogH1_exact : hsum (q11EdgeS001G039082P03LogY ^ 2) 1 5 = q11EdgeS001G039082P03LogH1 := by
  have hBridge1 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hInt2 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115578874695 : Int) * (-115578874695 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 983932753081 * 983932753081 := rfl
  have hBridge6 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03LogY ^ 2) = (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) := pow_two q11EdgeS001G039082P03LogY
  have hBridge8 : (q11EdgeS001G039082P03LogY ^ 2) = N3.frac (13358476275762511343025) (968123662585556114992561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P03LogH1 = N3.frac (68207213823800912096699803373196084678077954454507093004060472172262580378270887933370272889893037) (202924890589832437132088233235817591239675258318274243537499144004534440131501969679226418742559271) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P03LogH2 = N3.frac (70564887730532700413190009207898065003278951159076266534233207019178338912) (349343956824488369681576221138871198517469677219354199524496608905897975185) := rfl
  have hInt19 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (349343956824488369681576221138871198517469677219354199524496608905897975185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67641630196610812377362744411939197079891752772758081179166381334844813377167323226408806247519757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13358476275762511343025 : Int) * (70564887730532700413190009207898065003278951159076266534233207019178338912 : Int) * (67641630196610812377362744411939197079891752772758081179166381334844813377167323226408806247519757 : Int) = (188527875730033239779019653752295866062067227249670608298030279139255667034521568987155547457760 : Int) * 968123662585556114992561 * 349343956824488369681576221138871198517469677219354199524496608905897975185 := rfl
  have hBridge23 : ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH2) = N3.frac (188527875730033239779019653752295866062067227249670608298030279139255667034521568987155547457760) (67641630196610812377362744411939197079891752772758081179166381334844813377167323226408806247519757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67641630196610812377362744411939197079891752772758081179166381334844813377167323226408806247519757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (202924890589832437132088233235817591239675258318274243537499144004534440131501969679226418742559271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67641630196610812377362744411939197079891752772758081179166381334844813377167323226408806247519757 + (188527875730033239779019653752295866062067227249670608298030279139255667034521568987155547457760 : Int) * 3) * (202924890589832437132088233235817591239675258318274243537499144004534440131501969679226418742559271 : Int) = (68207213823800912096699803373196084678077954454507093004060472172262580378270887933370272889893037 : Int) * 3 * 67641630196610812377362744411939197079891752772758081179166381334844813377167323226408806247519757 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH2)) = N3.frac (68207213823800912096699803373196084678077954454507093004060472172262580378270887933370272889893037) (202924890589832437132088233235817591239675258318274243537499144004534440131501969679226418742559271) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (202924890589832437132088233235817591239675258318274243537499144004534440131501969679226418742559271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (202924890589832437132088233235817591239675258318274243537499144004534440131501969679226418742559271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68207213823800912096699803373196084678077954454507093004060472172262580378270887933370272889893037 : Int) * 202924890589832437132088233235817591239675258318274243537499144004534440131501969679226418742559271 = (68207213823800912096699803373196084678077954454507093004060472172262580378270887933370272889893037 : Int) * 202924890589832437132088233235817591239675258318274243537499144004534440131501969679226418742559271 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH2)) = q11EdgeS001G039082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P03LogY ^ 2) 1 4 q11EdgeS001G039082P03LogH2 q11EdgeS001G039082P03LogH1 q11EdgeS001G039082P03LogH2_exact hBridge32
theorem q11EdgeS001G039082P03LogH0_exact : hsum (q11EdgeS001G039082P03LogY ^ 2) 0 6 = q11EdgeS001G039082P03LogH0 := by
  have hBridge1 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hInt2 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115578874695 : Int) * (-115578874695 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 983932753081 * 983932753081 := rfl
  have hBridge6 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03LogY ^ 2) = (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) := pow_two q11EdgeS001G039082P03LogY
  have hBridge8 : (q11EdgeS001G039082P03LogY ^ 2) = N3.frac (13358476275762511343025) (968123662585556114992561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P03LogH0 = N3.frac (65789177585100978286852908267556826529920832840266756549860790733405607464047507074072198179581512253310302939185910866652) (65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P03LogH1 = N3.frac (68207213823800912096699803373196084678077954454507093004060472172262580378270887933370272889893037) (202924890589832437132088233235817591239675258318274243537499144004534440131501969679226418742559271) := rfl
  have hInt19 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (202924890589832437132088233235817591239675258318274243537499144004534440131501969679226418742559271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13358476275762511343025 : Int) * (68207213823800912096699803373196084678077954454507093004060472172262580378270887933370272889893037 : Int) * (65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677 : Int) = (303714815900368429594634869450359801278448179665205471513570426976460708489266587099432639491748418516026754197155338975 : Int) * 968123662585556114992561 * 202924890589832437132088233235817591239675258318274243537499144004534440131501969679226418742559271 := rfl
  have hBridge23 : ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH1) = N3.frac (303714815900368429594634869450359801278448179665205471513570426976460708489266587099432639491748418516026754197155338975) (65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677 + (303714815900368429594634869450359801278448179665205471513570426976460708489266587099432639491748418516026754197155338975 : Int) * 1) * (65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677 : Int) = (65789177585100978286852908267556826529920832840266756549860790733405607464047507074072198179581512253310302939185910866652 : Int) * 1 * 65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH1)) = N3.frac (65789177585100978286852908267556826529920832840266756549860790733405607464047507074072198179581512253310302939185910866652) (65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65789177585100978286852908267556826529920832840266756549860790733405607464047507074072198179581512253310302939185910866652 : Int) * 65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677 = (65789177585100978286852908267556826529920832840266756549860790733405607464047507074072198179581512253310302939185910866652 : Int) * 65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P03LogY ^ 2) * q11EdgeS001G039082P03LogH1)) = q11EdgeS001G039082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P03LogY ^ 2) 0 5 q11EdgeS001G039082P03LogH1 q11EdgeS001G039082P03LogH0 q11EdgeS001G039082P03LogH1_exact hBridge32
theorem q11EdgeS001G039082P03LogP0_exact : (q11EdgeS001G039082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P03LogP0 := by
  have hBridge1 : q11EdgeS001G039082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082P03LogP1_exact : (q11EdgeS001G039082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P03LogP1 := by
  have hBridge1 : q11EdgeS001G039082P03LogP1 = N3.frac (13358476275762511343025) (968123662585556114992561) := rfl
  have hBridge2 : q11EdgeS001G039082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hInt4 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115578874695 : Int) * (-115578874695 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 983932753081 * 983932753081 := rfl
  have hBridge8 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P03LogY ^ 2) = (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) := pow_two q11EdgeS001G039082P03LogY
  have hBridge10 : (q11EdgeS001G039082P03LogY ^ 2) = N3.frac (13358476275762511343025) (968123662585556114992561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13358476275762511343025 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 1 * 968123662585556114992561 := rfl
  have hBridge15 : (q11EdgeS001G039082P03LogP0 * (q11EdgeS001G039082P03LogY ^ 2)) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13358476275762511343025 : Int) * 968123662585556114992561 = (13358476275762511343025 : Int) * 968123662585556114992561 := rfl
  have hBridge19 : (q11EdgeS001G039082P03LogP0 * (q11EdgeS001G039082P03LogY ^ 2)) = q11EdgeS001G039082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P03LogY ^ 2) 0 q11EdgeS001G039082P03LogP0 q11EdgeS001G039082P03LogP1 q11EdgeS001G039082P03LogP0_exact hBridge19
theorem q11EdgeS001G039082P03LogP2_exact : (q11EdgeS001G039082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P03LogP2 := by
  have hBridge1 : q11EdgeS001G039082P03LogP2 = N3.frac (178448888410109854996017122011991789216150625) (937263426058071705049058479961945321121085338721) := rfl
  have hBridge2 : q11EdgeS001G039082P03LogP1 = N3.frac (13358476275762511343025) (968123662585556114992561) := rfl
  have hBridge3 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hInt4 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115578874695 : Int) * (-115578874695 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 983932753081 * 983932753081 := rfl
  have hBridge8 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P03LogY ^ 2) = (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) := pow_two q11EdgeS001G039082P03LogY
  have hBridge10 : (q11EdgeS001G039082P03LogY ^ 2) = N3.frac (13358476275762511343025) (968123662585556114992561) := hBridge9.trans hBridge8
  have hInt11 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (937263426058071705049058479961945321121085338721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13358476275762511343025 : Int) * (13358476275762511343025 : Int) * (937263426058071705049058479961945321121085338721 : Int) = (178448888410109854996017122011991789216150625 : Int) * 968123662585556114992561 * 968123662585556114992561 := rfl
  have hBridge15 : (q11EdgeS001G039082P03LogP1 * (q11EdgeS001G039082P03LogY ^ 2)) = N3.frac (178448888410109854996017122011991789216150625) (937263426058071705049058479961945321121085338721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (937263426058071705049058479961945321121085338721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (937263426058071705049058479961945321121085338721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178448888410109854996017122011991789216150625 : Int) * 937263426058071705049058479961945321121085338721 = (178448888410109854996017122011991789216150625 : Int) * 937263426058071705049058479961945321121085338721 := rfl
  have hBridge19 : (q11EdgeS001G039082P03LogP1 * (q11EdgeS001G039082P03LogY ^ 2)) = q11EdgeS001G039082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P03LogY ^ 2) 1 q11EdgeS001G039082P03LogP1 q11EdgeS001G039082P03LogP2 q11EdgeS001G039082P03LogP1_exact hBridge19
theorem q11EdgeS001G039082P03LogP3_exact : (q11EdgeS001G039082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P03LogP3 := by
  have hBridge1 : q11EdgeS001G039082P03LogP3 = N3.frac (2383805242262644269670896166411773603470008120239401600089443140625) (907386900842826934237860314646418697447973187582738180583108075080254481) := rfl
  have hBridge2 : q11EdgeS001G039082P03LogP2 = N3.frac (178448888410109854996017122011991789216150625) (937263426058071705049058479961945321121085338721) := rfl
  have hBridge3 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hInt4 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115578874695 : Int) * (-115578874695 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 983932753081 * 983932753081 := rfl
  have hBridge8 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P03LogY ^ 2) = (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) := pow_two q11EdgeS001G039082P03LogY
  have hBridge10 : (q11EdgeS001G039082P03LogY ^ 2) = N3.frac (13358476275762511343025) (968123662585556114992561) := hBridge9.trans hBridge8
  have hInt11 : (937263426058071705049058479961945321121085338721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (907386900842826934237860314646418697447973187582738180583108075080254481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (178448888410109854996017122011991789216150625 : Int) * (13358476275762511343025 : Int) * (907386900842826934237860314646418697447973187582738180583108075080254481 : Int) = (2383805242262644269670896166411773603470008120239401600089443140625 : Int) * 937263426058071705049058479961945321121085338721 * 968123662585556114992561 := rfl
  have hBridge15 : (q11EdgeS001G039082P03LogP2 * (q11EdgeS001G039082P03LogY ^ 2)) = N3.frac (2383805242262644269670896166411773603470008120239401600089443140625) (907386900842826934237860314646418697447973187582738180583108075080254481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (907386900842826934237860314646418697447973187582738180583108075080254481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (907386900842826934237860314646418697447973187582738180583108075080254481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2383805242262644269670896166411773603470008120239401600089443140625 : Int) * 907386900842826934237860314646418697447973187582738180583108075080254481 = (2383805242262644269670896166411773603470008120239401600089443140625 : Int) * 907386900842826934237860314646418697447973187582738180583108075080254481 := rfl
  have hBridge19 : (q11EdgeS001G039082P03LogP2 * (q11EdgeS001G039082P03LogY ^ 2)) = q11EdgeS001G039082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P03LogY ^ 2) 2 q11EdgeS001G039082P03LogP2 q11EdgeS001G039082P03LogP3 q11EdgeS001G039082P03LogP2_exact hBridge19
theorem q11EdgeS001G039082P03LogP4_exact : (q11EdgeS001G039082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P03LogP4 := by
  have hBridge1 : q11EdgeS001G039082P03LogP4 = N3.frac (31844005774803839331951092868854704873231326533829553287063265870607086421157342687890625) (878462729826114446459256420934275286751840945100754301028134822530452121781393808135179301915841) := rfl
  have hBridge2 : q11EdgeS001G039082P03LogP3 = N3.frac (2383805242262644269670896166411773603470008120239401600089443140625) (907386900842826934237860314646418697447973187582738180583108075080254481) := rfl
  have hBridge3 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hInt4 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115578874695 : Int) * (-115578874695 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 983932753081 * 983932753081 := rfl
  have hBridge8 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P03LogY ^ 2) = (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) := pow_two q11EdgeS001G039082P03LogY
  have hBridge10 : (q11EdgeS001G039082P03LogY ^ 2) = N3.frac (13358476275762511343025) (968123662585556114992561) := hBridge9.trans hBridge8
  have hInt11 : (907386900842826934237860314646418697447973187582738180583108075080254481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (878462729826114446459256420934275286751840945100754301028134822530452121781393808135179301915841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2383805242262644269670896166411773603470008120239401600089443140625 : Int) * (13358476275762511343025 : Int) * (878462729826114446459256420934275286751840945100754301028134822530452121781393808135179301915841 : Int) = (31844005774803839331951092868854704873231326533829553287063265870607086421157342687890625 : Int) * 907386900842826934237860314646418697447973187582738180583108075080254481 * 968123662585556114992561 := rfl
  have hBridge15 : (q11EdgeS001G039082P03LogP3 * (q11EdgeS001G039082P03LogY ^ 2)) = N3.frac (31844005774803839331951092868854704873231326533829553287063265870607086421157342687890625) (878462729826114446459256420934275286751840945100754301028134822530452121781393808135179301915841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (878462729826114446459256420934275286751840945100754301028134822530452121781393808135179301915841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (878462729826114446459256420934275286751840945100754301028134822530452121781393808135179301915841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31844005774803839331951092868854704873231326533829553287063265870607086421157342687890625 : Int) * 878462729826114446459256420934275286751840945100754301028134822530452121781393808135179301915841 = (31844005774803839331951092868854704873231326533829553287063265870607086421157342687890625 : Int) * 878462729826114446459256420934275286751840945100754301028134822530452121781393808135179301915841 := rfl
  have hBridge19 : (q11EdgeS001G039082P03LogP3 * (q11EdgeS001G039082P03LogY ^ 2)) = q11EdgeS001G039082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P03LogY ^ 2) 3 q11EdgeS001G039082P03LogP3 q11EdgeS001G039082P03LogP4 q11EdgeS001G039082P03LogP3_exact hBridge19
theorem q11EdgeS001G039082P03LogP5_exact : (q11EdgeS001G039082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P03LogP5 := by
  have hBridge1 : q11EdgeS001G039082P03LogP5 = N3.frac (425387395667961496105422054783849608088234459295417703645895592329876398021044275677310570005205518873056640625) (850460555444163764379977576598785282190160839748072091926587276706872035786470655674970981040126803049276314090763058801) := rfl
  have hBridge2 : q11EdgeS001G039082P03LogP4 = N3.frac (31844005774803839331951092868854704873231326533829553287063265870607086421157342687890625) (878462729826114446459256420934275286751840945100754301028134822530452121781393808135179301915841) := rfl
  have hBridge3 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hInt4 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115578874695 : Int) * (-115578874695 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 983932753081 * 983932753081 := rfl
  have hBridge8 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P03LogY ^ 2) = (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) := pow_two q11EdgeS001G039082P03LogY
  have hBridge10 : (q11EdgeS001G039082P03LogY ^ 2) = N3.frac (13358476275762511343025) (968123662585556114992561) := hBridge9.trans hBridge8
  have hInt11 : (878462729826114446459256420934275286751840945100754301028134822530452121781393808135179301915841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (850460555444163764379977576598785282190160839748072091926587276706872035786470655674970981040126803049276314090763058801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31844005774803839331951092868854704873231326533829553287063265870607086421157342687890625 : Int) * (13358476275762511343025 : Int) * (850460555444163764379977576598785282190160839748072091926587276706872035786470655674970981040126803049276314090763058801 : Int) = (425387395667961496105422054783849608088234459295417703645895592329876398021044275677310570005205518873056640625 : Int) * 878462729826114446459256420934275286751840945100754301028134822530452121781393808135179301915841 * 968123662585556114992561 := rfl
  have hBridge15 : (q11EdgeS001G039082P03LogP4 * (q11EdgeS001G039082P03LogY ^ 2)) = N3.frac (425387395667961496105422054783849608088234459295417703645895592329876398021044275677310570005205518873056640625) (850460555444163764379977576598785282190160839748072091926587276706872035786470655674970981040126803049276314090763058801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (850460555444163764379977576598785282190160839748072091926587276706872035786470655674970981040126803049276314090763058801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (850460555444163764379977576598785282190160839748072091926587276706872035786470655674970981040126803049276314090763058801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (425387395667961496105422054783849608088234459295417703645895592329876398021044275677310570005205518873056640625 : Int) * 850460555444163764379977576598785282190160839748072091926587276706872035786470655674970981040126803049276314090763058801 = (425387395667961496105422054783849608088234459295417703645895592329876398021044275677310570005205518873056640625 : Int) * 850460555444163764379977576598785282190160839748072091926587276706872035786470655674970981040126803049276314090763058801 := rfl
  have hBridge19 : (q11EdgeS001G039082P03LogP4 * (q11EdgeS001G039082P03LogY ^ 2)) = q11EdgeS001G039082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P03LogY ^ 2) 4 q11EdgeS001G039082P03LogP4 q11EdgeS001G039082P03LogP5 q11EdgeS001G039082P03LogP4_exact hBridge19
theorem q11EdgeS001G039082P03LogP6_exact : (q11EdgeS001G039082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P03LogP6 := by
  have hBridge1 : q11EdgeS001G039082P03LogP6 = N3.frac (5682527433038864137714469805051138920792416421878270170627110919701119123782958848447188728080958974619489411957300075404863525390625) (823350987821150238899549108156867431442718862912029619909774375889633658516057121553438293532623284700447352420358621613368856858508931720579361) := rfl
  have hBridge2 : q11EdgeS001G039082P03LogP5 = N3.frac (425387395667961496105422054783849608088234459295417703645895592329876398021044275677310570005205518873056640625) (850460555444163764379977576598785282190160839748072091926587276706872035786470655674970981040126803049276314090763058801) := rfl
  have hBridge3 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hInt4 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115578874695 : Int) * (-115578874695 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 983932753081 * 983932753081 := rfl
  have hBridge8 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P03LogY ^ 2) = (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) := pow_two q11EdgeS001G039082P03LogY
  have hBridge10 : (q11EdgeS001G039082P03LogY ^ 2) = N3.frac (13358476275762511343025) (968123662585556114992561) := hBridge9.trans hBridge8
  have hInt11 : (850460555444163764379977576598785282190160839748072091926587276706872035786470655674970981040126803049276314090763058801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (823350987821150238899549108156867431442718862912029619909774375889633658516057121553438293532623284700447352420358621613368856858508931720579361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (425387395667961496105422054783849608088234459295417703645895592329876398021044275677310570005205518873056640625 : Int) * (13358476275762511343025 : Int) * (823350987821150238899549108156867431442718862912029619909774375889633658516057121553438293532623284700447352420358621613368856858508931720579361 : Int) = (5682527433038864137714469805051138920792416421878270170627110919701119123782958848447188728080958974619489411957300075404863525390625 : Int) * 850460555444163764379977576598785282190160839748072091926587276706872035786470655674970981040126803049276314090763058801 * 968123662585556114992561 := rfl
  have hBridge15 : (q11EdgeS001G039082P03LogP5 * (q11EdgeS001G039082P03LogY ^ 2)) = N3.frac (5682527433038864137714469805051138920792416421878270170627110919701119123782958848447188728080958974619489411957300075404863525390625) (823350987821150238899549108156867431442718862912029619909774375889633658516057121553438293532623284700447352420358621613368856858508931720579361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (823350987821150238899549108156867431442718862912029619909774375889633658516057121553438293532623284700447352420358621613368856858508931720579361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (823350987821150238899549108156867431442718862912029619909774375889633658516057121553438293532623284700447352420358621613368856858508931720579361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5682527433038864137714469805051138920792416421878270170627110919701119123782958848447188728080958974619489411957300075404863525390625 : Int) * 823350987821150238899549108156867431442718862912029619909774375889633658516057121553438293532623284700447352420358621613368856858508931720579361 = (5682527433038864137714469805051138920792416421878270170627110919701119123782958848447188728080958974619489411957300075404863525390625 : Int) * 823350987821150238899549108156867431442718862912029619909774375889633658516057121553438293532623284700447352420358621613368856858508931720579361 := rfl
  have hBridge19 : (q11EdgeS001G039082P03LogP5 * (q11EdgeS001G039082P03LogY ^ 2)) = q11EdgeS001G039082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P03LogY ^ 2) 5 q11EdgeS001G039082P03LogP5 q11EdgeS001G039082P03LogP6 q11EdgeS001G039082P03LogP5_exact hBridge19
def q11EdgeS001G039082P03LogPositive : QI := ⟨((1264737770317 : Rat) / 1099511627776), ((1264737770323 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082P03LogPositive_exact : logPos q11EdgeS001G039082P03LogArgument q11EdgeS001G039082P03LogK = q11EdgeS001G039082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082P03LogArgument q11EdgeS001G039082P03LogK q11EdgeS001G039082P03LogDown q11EdgeS001G039082P03LogUp q11EdgeS001G039082P03LogY q11EdgeS001G039082P03LogH0 q11EdgeS001G039082P03LogP6 q11EdgeS001G039082P03LogPositive
    q11EdgeS001G039082P03LogDown_exact q11EdgeS001G039082P03LogUp_exact q11EdgeS001G039082P03LogY_exact q11EdgeS001G039082P03LogH0_exact q11EdgeS001G039082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P03LogDown = N3.frac (434176939193) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G039082P03LogUp = N3.frac (868353878387) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082P03LogY = N3.frac (-115578874695) (983932753081) := rfl
  have hBridge7 : q11EdgeS001G039082P03LogH0 = N3.frac (65789177585100978286852908267556826529920832840266756549860790733405607464047507074072198179581512253310302939185910866652) (65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677) := rfl
  have hBridge8 : q11EdgeS001G039082P03LogP6 = N3.frac (5682527433038864137714469805051138920792416421878270170627110919701119123782958848447188728080958974619489411957300075404863525390625) (823350987821150238899549108156867431442718862912029619909774375889633658516057121553438293532623284700447352420358621613368856858508931720579361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (434176939193 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434176939192 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (983932753081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983932753080 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-115578874695 : Int) * 1 < (0 : Int) * 983932753081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115578874694 rfl
  have hBridge16 : q11EdgeS001G039082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G039082P03LogY) = N3.frac (115578874695) (983932753081) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-115578874695) (983932753081))
  have hInt18 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64433291669282882150436319375063480940662629296610687946097024803348458811458198501383391313328847205836240225956659871375287502522837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-115578874695 : Int) * (65789177585100978286852908267556826529920832840266756549860790733405607464047507074072198179581512253310302939185910866652 : Int) * (64433291669282882150436319375063480940662629296610687946097024803348458811458198501383391313328847205836240225956659871375287502522837 : Int) = (-7603839112395488668338088050552279987293571607115232405650430851869903855697503537641316676781058712263958602360658597366210362171140 : Int) * 983932753081 * 65485462769200609857258273398106466728642384660601551078347220306429146755558240486972765540089763834794276184988755527677 := rfl
  have hBridge22 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogH0) = N3.frac (-7603839112395488668338088050552279987293571607115232405650430851869903855697503537641316676781058712263958602360658597366210362171140) (64433291669282882150436319375063480940662629296610687946097024803348458811458198501383391313328847205836240225956659871375287502522837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64433291669282882150436319375063480940662629296610687946097024803348458811458198501383391313328847205836240225956659871375287502522837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64433291669282882150436319375063480940662629296610687946097024803348458811458198501383391313328847205836240225956659871375287502522837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7603839112395488668338088050552279987293571607115232405650430851869903855697503537641316676781058712263958602360658597366210362171140 : Int) * (64433291669282882150436319375063480940662629296610687946097024803348458811458198501383391313328847205836240225956659871375287502522837 : Int) = (-15207678224790977336676176101104559974587143214230464811300861703739807711395007075282633353562117424527917204721317194732420724342280 : Int) * 1 * 64433291669282882150436319375063480940662629296610687946097024803348458811458198501383391313328847205836240225956659871375287502522837 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogH0)) = N3.frac (-15207678224790977336676176101104559974587143214230464811300861703739807711395007075282633353562117424527917204721317194732420724342280) (64433291669282882150436319375063480940662629296610687946097024803348458811458198501383391313328847205836240225956659871375287502522837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (823350987821150238899549108156867431442718862912029619909774375889633658516057121553438293532623284700447352420358621613368856858508931720579361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (810122004198825256200554213798344805436179394536923128631242312490635794232226304655130803617004625603356429859260907357376369283938502068457900893077761241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115578874695 : Int) * (5682527433038864137714469805051138920792416421878270170627110919701119123782958848447188728080958974619489411957300075404863525390625 : Int) * (810122004198825256200554213798344805436179394536923128631242312490635794232226304655130803617004625603356429859260907357376369283938502068457900893077761241 : Int) = (656780126134098881238029929286366663393304227730528844594267122558001854058978795121019121327885585142981652049492020105732772794698997802734375 : Int) * 983932753081 * 823350987821150238899549108156867431442718862912029619909774375889633658516057121553438293532623284700447352420358621613368856858508931720579361 := rfl
  have hBridge32 : ((-q11EdgeS001G039082P03LogY) * q11EdgeS001G039082P03LogP6) = N3.frac (656780126134098881238029929286366663393304227730528844594267122558001854058978795121019121327885585142981652049492020105732772794698997802734375) (810122004198825256200554213798344805436179394536923128631242312490635794232226304655130803617004625603356429859260907357376369283938502068457900893077761241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (983932753081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-115578874695 : Int) * (-115578874695 : Int) * (968123662585556114992561 : Int) = (13358476275762511343025 : Int) * 983932753081 * 983932753081 := rfl
  have hBridge37 : (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) = N3.frac (13358476275762511343025) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G039082P03LogY ^ 2) = (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogY) := pow_two q11EdgeS001G039082P03LogY
  have hBridge39 : (q11EdgeS001G039082P03LogY ^ 2) = N3.frac (13358476275762511343025) (968123662585556114992561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 968123662585556114992561 - (13358476275762511343025 : Int) * 1) * (968123662585556114992561 : Int) = (954765186309793603649536 : Int) * 1 * 968123662585556114992561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G039082P03LogY ^ 2)) = N3.frac (954765186309793603649536) (968123662585556114992561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (810122004198825256200554213798344805436179394536923128631242312490635794232226304655130803617004625603356429859260907357376369283938502068457900893077761241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (968123662585556114992561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (798943684742547312781898486683055450439540772461798583635946833121415475416895953841100161100951620555265274606533116575260498220201868108230155938316681216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (954765186309793603649536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (656780126134098881238029929286366663393304227730528844594267122558001854058978795121019121327885585142981652049492020105732772794698997802734375 : Int) * 968123662585556114992561 * (798943684742547312781898486683055450439540772461798583635946833121415475416895953841100161100951620555265274606533116575260498220201868108230155938316681216 : Int) = (656780126134098881238029929286366663393304227730528844594267122558001854058978795121019121327885585142981652049492020105732772794698997802734375 : Int) * 810122004198825256200554213798344805436179394536923128631242312490635794232226304655130803617004625603356429859260907357376369283938502068457900893077761241 * (954765186309793603649536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G039082P03LogY) * q11EdgeS001G039082P03LogP6) / ((1 : Rat) - (q11EdgeS001G039082P03LogY ^ 2))) = N3.frac (656780126134098881238029929286366663393304227730528844594267122558001854058978795121019121327885585142981652049492020105732772794698997802734375) (798943684742547312781898486683055450439540772461798583635946833121415475416895953841100161100951620555265274606533116575260498220201868108230155938316681216) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (798943684742547312781898486683055450439540772461798583635946833121415475416895953841100161100951620555265274606533116575260498220201868108230155938316681216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (399471842371273656390949243341527725219770386230899291817973416560707737708447976920550080550475810277632637303266558287630249110100934054115077969158340608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (656780126134098881238029929286366663393304227730528844594267122558001854058978795121019121327885585142981652049492020105732772794698997802734375 : Int) * (399471842371273656390949243341527725219770386230899291817973416560707737708447976920550080550475810277632637303266558287630249110100934054115077969158340608 : Int) = (656780126134098881238029929286366663393304227730528844594267122558001854058978795121019121327885585142981652049492020105732772794698997802734375 : Int) * 1 * 798943684742547312781898486683055450439540772461798583635946833121415475416895953841100161100951620555265274606533116575260498220201868108230155938316681216 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G039082P03LogY) * q11EdgeS001G039082P03LogP6) / ((1 : Rat) - (q11EdgeS001G039082P03LogY ^ 2)))) = N3.frac (656780126134098881238029929286366663393304227730528844594267122558001854058978795121019121327885585142981652049492020105732772794698997802734375) (399471842371273656390949243341527725219770386230899291817973416560707737708447976920550080550475810277632637303266558287630249110100934054115077969158340608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G039082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G039082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G039082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G039082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((868353878387 : Int) * 549755813888 - (434176939193 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G039082P03LogUp - q11EdgeS001G039082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (868353878386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (434176939193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (868353878386 : Int) = (1 : Int) * 1099511627776 * (434176939193 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G039082P03LogUp - q11EdgeS001G039082P03LogDown) / q11EdgeS001G039082P03LogDown) = N3.frac (1) (868353878386) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (64433291669282882150436319375063480940662629296610687946097024803348458811458198501383391313328847205836240225956659871375287502522837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (399471842371273656390949243341527725219770386230899291817973416560707737708447976920550080550475810277632637303266558287630249110100934054115077969158340608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15207678224790977336676176101104559974587143214230464811300861703739807711395007075282633353562117424527917204721317194732420724342280 : Int) * 399471842371273656390949243341527725219770386230899291817973416560707737708447976920550080550475810277632637303266558287630249110100934054115077969158340608 - (656780126134098881238029929286366663393304227730528844594267122558001854058978795121019121327885585142981652049492020105732772794698997802734375 : Int) * 64433291669282882150436319375063480940662629296610687946097024803348458811458198501383391313328847205836240225956659871375287502522837) * (30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816 : Int) = (-7259880866866546433899320199544297756336960082284973717482757394827469898963805324134602655261571147823246995731637606201895179175534630689022999851424137915 : Int) * 64433291669282882150436319375063480940662629296610687946097024803348458811458198501383391313328847205836240225956659871375287502522837 * 399471842371273656390949243341527725219770386230899291817973416560707737708447976920550080550475810277632637303266558287630249110100934054115077969158340608 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P03LogY) * q11EdgeS001G039082P03LogP6) / ((1 : Rat) - (q11EdgeS001G039082P03LogY ^ 2))))) = N3.frac (-7259880866866546433899320199544297756336960082284973717482757394827469898963805324134602655261571147823246995731637606201895179175534630689022999851424137915) (30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G039082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14667192393583331843425317639015977307282600278749106154434181726062057401442763434830835438912695594490868126083147520135655012835393868525915624439808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7259880866866546433899320199544297756336960082284973717482757394827469898963805324134602655261571147823246995731637606201895179175534630689022999851424137915 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816) * (14667192393583331843425317639015977307282600278749106154434181726062057401442763434830835438912695594490868126083147520135655012835393868525915624439808000000000000000000000 : Int) = (16871265147235240622858442166589027003224546324278167887759084272251849189161632642856545334457543667735852604927970872257963231850942621569858015493905568882436942120159497 : Int) * 30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P03LogY) * q11EdgeS001G039082P03LogP6) / ((1 : Rat) - (q11EdgeS001G039082P03LogY ^ 2))))) + ((q11EdgeS001G039082P03LogK : Rat) * L2.lo)) = N3.frac (16871265147235240622858442166589027003224546324278167887759084272251849189161632642856545334457543667735852604927970872257963231850942621569858015493905568882436942120159497) (14667192393583331843425317639015977307282600278749106154434181726062057401442763434830835438912695594490868126083147520135655012835393868525915624439808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (64433291669282882150436319375063480940662629296610687946097024803348458811458198501383391313328847205836240225956659871375287502522837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (399471842371273656390949243341527725219770386230899291817973416560707737708447976920550080550475810277632637303266558287630249110100934054115077969158340608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15207678224790977336676176101104559974587143214230464811300861703739807711395007075282633353562117424527917204721317194732420724342280 : Int) * 399471842371273656390949243341527725219770386230899291817973416560707737708447976920550080550475810277632637303266558287630249110100934054115077969158340608 + (656780126134098881238029929286366663393304227730528844594267122558001854058978795121019121327885585142981652049492020105732772794698997802734375 : Int) * 64433291669282882150436319375063480940662629296610687946097024803348458811458198501383391313328847205836240225956659871375287502522837) * (30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816 : Int) = (-7259880866765402294474668971833641147226859616122404866412255952759952762089873038609519920812934203138752615619618431786273408079251783678639354189803044165 : Int) * 64433291669282882150436319375063480940662629296610687946097024803348458811458198501383391313328847205836240225956659871375287502522837 * 399471842371273656390949243341527725219770386230899291817973416560707737708447976920550080550475810277632637303266558287630249110100934054115077969158340608 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P03LogY) * q11EdgeS001G039082P03LogP6) / ((1 : Rat) - (q11EdgeS001G039082P03LogY ^ 2))))) = N3.frac (-7259880866765402294474668971833641147226859616122404866412255952759952762089873038609519920812934203138752615619618431786273408079251783678639354189803044165) (30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (868353878386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7259880866765402294474668971833641147226859616122404866412255952759952762089873038609519920812934203138752615619618431786273408079251783678639354189803044165 : Int) * 868353878386 + (1 : Int) * 30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816) * (30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816 : Int) = (-7259880866729979717771539470827721640814506488626204506809271711048266601146092883487956273755715914953367926001385134877206719508249873103799917081561283909 : Int) * 30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816 * 868353878386 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P03LogY) * q11EdgeS001G039082P03LogP6) / ((1 : Rat) - (q11EdgeS001G039082P03LogY ^ 2))))) + ((q11EdgeS001G039082P03LogUp - q11EdgeS001G039082P03LogDown) / q11EdgeS001G039082P03LogDown)) = N3.frac (-7259880866729979717771539470827721640814506488626204506809271711048266601146092883487956273755715914953367926001385134877206719508249873103799917081561283909) (30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G039082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14667192393583331843425317639015977307282600278749106154434181726062057401442763434830835438912695594490868126083147520135655012835393868525915624439808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7259880866729979717771539470827721640814506488626204506809271711048266601146092883487956273755715914953367926001385134877206719508249873103799917081561283909 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816) * (14667192393583331843425317639015977307282600278749106154434181726062057401442763434830835438912695594490868126083147520135655012835393868525915624439808000000000000000000000 : Int) = (16871265147300360707711280393118030269848357939808832560781035148134361181023777278437082831555015010449992439396347864534843441684081949363703259488054966661107120537007863 : Int) * 30759331862588071542103091737297634841922319739779245469983953075174495803550494222882356202386637391377713072351524988147529181477771922166861003625192226816 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P03LogY) * q11EdgeS001G039082P03LogP6) / ((1 : Rat) - (q11EdgeS001G039082P03LogY ^ 2))))) + ((q11EdgeS001G039082P03LogUp - q11EdgeS001G039082P03LogDown) / q11EdgeS001G039082P03LogDown)) + ((q11EdgeS001G039082P03LogK : Rat) * L2.hi)) = N3.frac (16871265147300360707711280393118030269848357939808832560781035148134361181023777278437082831555015010449992439396347864534843441684081949363703259488054966661107120537007863) (14667192393583331843425317639015977307282600278749106154434181726062057401442763434830835438912695594490868126083147520135655012835393868525915624439808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14667192393583331843425317639015977307282600278749106154434181726062057401442763434830835438912695594490868126083147520135655012835393868525915624439808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1264737770317 : Int) * 14667192393583331843425317639015977307282600278749106154434181726062057401442763434830835438912695594490868126083147520135655012835393868525915624439808000000000000000000000 ≤ (16871265147235240622858442166589027003224546324278167887759084272251849189161632642856545334457543667735852604927970872257963231850942621569858015493905568882436942120159497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6070309640484273933299416384174687091098726873173154164678084326784838450089870056563495074319247439479067823311531325027553822291784728029618553980399408212465131215388672 rfl
  have hInt115 : (16871265147235240622858442166589027003224546324278167887759084272251849189161632642856545334457543667735852604927970872257963231850942621569858015493905568882436942120159497 : Int) * 1099511627776 < ((1264737770317 : Int)+1) * 14667192393583331843425317639015977307282600278749106154434181726062057401442763434830835438912695594490868126083147520135655012835393868525915624439808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8596882753099057910125901254841290216183873405575951989756097399277218951352893378267340364593448155011800302771616195108101190543609140496297070459408591787534868784611327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P03LogY) * q11EdgeS001G039082P03LogP6) / ((1 : Rat) - (q11EdgeS001G039082P03LogY ^ 2))))) + ((q11EdgeS001G039082P03LogK : Rat) * L2.lo))) = N3.frac (1264737770317) 1099511627776 := root129_rdn_cert (1264737770317 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14667192393583331843425317639015977307282600278749106154434181726062057401442763434830835438912695594490868126083147520135655012835393868525915624439808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1264737770323 : Int)-1) * 14667192393583331843425317639015977307282600278749106154434181726062057401442763434830835438912695594490868126083147520135655012835393868525915624439808000000000000000000000 < (16871265147300360707711280393118030269848357939808832560781035148134361181023777278437082831555015010449992439396347864534843441684081949363703259488054966661107120537007863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4334638170023014580674236349463241788383122157011623913196876400661265104379163061054909240892016715033105568075333728944742408928038563643132603937125851949754695641202687 rfl
  have hInt119 : (16871265147300360707711280393118030269848357939808832560781035148134361181023777278437082831555015010449992439396347864534843441684081949363703259488054966661107120537007863 : Int) * 1099511627776 ≤ (1264737770323 : Int) * 14667192393583331843425317639015977307282600278749106154434181726062057401442763434830835438912695594490868126083147520135655012835393868525915624439808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10332554223560317262751081289552735518899478121737482241237305325400792297063600373775926198020678879457762558007813791190912603907355304882783020502682148050245304358797312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P03LogY) * q11EdgeS001G039082P03LogP6) / ((1 : Rat) - (q11EdgeS001G039082P03LogY ^ 2))))) + ((q11EdgeS001G039082P03LogUp - q11EdgeS001G039082P03LogDown) / q11EdgeS001G039082P03LogDown)) + ((q11EdgeS001G039082P03LogK : Rat) * L2.hi))) = N3.frac (1264737770323) 1099511627776 := root129_rup_cert (1264737770323 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G039082P03LogPositive.lo = N3.frac (1264737770317) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G039082P03LogPositive.hi = N3.frac (1264737770323) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1264737770317 : Int) * 1099511627776 = (1264737770317 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P03LogY) * q11EdgeS001G039082P03LogP6) / ((1 : Rat) - (q11EdgeS001G039082P03LogY ^ 2))))) + ((q11EdgeS001G039082P03LogK : Rat) * L2.lo))) = q11EdgeS001G039082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1264737770323 : Int) * 1099511627776 = (1264737770323 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G039082P03LogY * q11EdgeS001G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P03LogY) * q11EdgeS001G039082P03LogP6) / ((1 : Rat) - (q11EdgeS001G039082P03LogY ^ 2))))) + ((q11EdgeS001G039082P03LogUp - q11EdgeS001G039082P03LogDown) / q11EdgeS001G039082P03LogDown)) + ((q11EdgeS001G039082P03LogK : Rat) * L2.hi))) = q11EdgeS001G039082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G039082P03LogValue : QI := ⟨((1264737770317 : Rat) / 1099511627776), ((1264737770323 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082P03LogValue_exact : logI q11EdgeS001G039082P03LogArgument = q11EdgeS001G039082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082P03LogArgument q11EdgeS001G039082P03LogK q11EdgeS001G039082P03LogPositive q11EdgeS001G039082P03LogValue q11EdgeS001G039082P03LogK_exact q11EdgeS001G039082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P03LogArgument = N3.frac (4972884714751244761346238670216969984690881) (1574169443919425734869788788180782376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1574169443919425734869788788180782376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1574169443919425734869788788180782376562499 rfl
  have hInt7 : (0 : Int) * 1574169443919425734869788788180782376562500 < (4972884714751244761346238670216969984690881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4972884714751244761346238670216969984690880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P03LogPositive.lo = N3.frac (1264737770317) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G039082P03LogPositive.hi = N3.frac (1264737770323) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G039082P03LogValue.lo = N3.frac (1264737770317) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G039082P03LogValue.hi = N3.frac (1264737770323) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1264737770317 : Int) * 1099511627776 = (1264737770317 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G039082P03LogPositive.lo = q11EdgeS001G039082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1264737770323 : Int) * 1099511627776 = (1264737770323 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G039082P03LogPositive.hi = q11EdgeS001G039082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082P03AtanMagnitude : Rat := ((741046089928901919797 : Rat) / 58253228962500000000)
def q11EdgeS001G039082P03AtanReduced : Rat := ((58253228962500000000 : Rat) / 741046089928901919797)
def q11EdgeS001G039082P03AtanRatio : Rat := ((58253228962500000000 : Rat) / 741046089928901919797)
def q11EdgeS001G039082P03AtanDown : Rat := ((86432009385 : Rat) / 1099511627776)
def q11EdgeS001G039082P03AtanUp : Rat := ((43216004693 : Rat) / 549755813888)
def q11EdgeS001G039082P03AtanIndex : Nat := 0
theorem q11EdgeS001G039082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082P03AtanArgument = q11EdgeS001G039082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082P03AtanArgument = N3.frac (741046089928901919797) (58253228962500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (58253228962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58253228962499999999 rfl
  have hInt5 : (0 : Int) * 58253228962500000000 ≤ (741046089928901919797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741046089928901919797 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082P03AtanMagnitude = N3.frac (741046089928901919797) (58253228962500000000) := rfl
  have hInt8 : (58253228962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58253228962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (741046089928901919797 : Int) * 58253228962500000000 = (741046089928901919797 : Int) * 58253228962500000000 := rfl
  have hBridge11 : q11EdgeS001G039082P03AtanArgument = q11EdgeS001G039082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082P03AtanMagnitude = q11EdgeS001G039082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G039082P03AtanMagnitude = N3.frac (741046089928901919797) (58253228962500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (58253228962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58253228962499999999 rfl
  have hInt5 : (1 : Int) * 58253228962500000000 < (741046089928901919797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682792860966401919796 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (58253228962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (741046089928901919797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (741046089928901919797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 58253228962500000000 * (741046089928901919797 : Int) = (58253228962500000000 : Int) * 1 * (741046089928901919797 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082P03AtanMagnitude) = N3.frac (58253228962500000000) (741046089928901919797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082P03AtanReduced = N3.frac (58253228962500000000) (741046089928901919797) := rfl
  have hInt14 : (741046089928901919797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (741046089928901919797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (58253228962500000000 : Int) * 741046089928901919797 = (58253228962500000000 : Int) * 741046089928901919797 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082P03AtanMagnitude) = q11EdgeS001G039082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082P03AtanIndex_exact : atIdx q11EdgeS001G039082P03AtanReduced = q11EdgeS001G039082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G039082P03AtanReduced = N3.frac (58253228962500000000) (741046089928901919797) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (741046089928901919797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741046089928901919796 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (58253228962500000000 : Int) * 8 < (1 : Int) * 741046089928901919797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275020258228901919796 rfl
  have hBridge13 : q11EdgeS001G039082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082P03AtanIndex]
theorem q11EdgeS001G039082P03AtanRatio_exact : (q11EdgeS001G039082P03AtanReduced - (q11EdgeS001G039082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082P03AtanReduced * ((q11EdgeS001G039082P03AtanIndex : Rat) / 4)) = q11EdgeS001G039082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G039082P03AtanReduced = N3.frac (58253228962500000000) (741046089928901919797) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (741046089928901919797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (741046089928901919797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((58253228962500000000 : Int) * 1 - (0 : Int) * 741046089928901919797) * (741046089928901919797 : Int) = (58253228962500000000 : Int) * 741046089928901919797 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082P03AtanReduced - ((q11EdgeS001G039082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (58253228962500000000) (741046089928901919797) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (741046089928901919797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58253228962500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 741046089928901919797 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082P03AtanReduced * ((q11EdgeS001G039082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082P03AtanReduced * ((q11EdgeS001G039082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (741046089928901919797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (741046089928901919797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (58253228962500000000 : Int) * 1 * (741046089928901919797 : Int) = (58253228962500000000 : Int) * 741046089928901919797 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P03AtanReduced - ((q11EdgeS001G039082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P03AtanReduced * ((q11EdgeS001G039082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (58253228962500000000) (741046089928901919797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082P03AtanRatio = N3.frac (58253228962500000000) (741046089928901919797) := rfl
  have hInt35 : (741046089928901919797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (741046089928901919797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (58253228962500000000 : Int) * 741046089928901919797 = (58253228962500000000 : Int) * 741046089928901919797 := rfl
  have hBridge38 : ((q11EdgeS001G039082P03AtanReduced - ((q11EdgeS001G039082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P03AtanReduced * ((q11EdgeS001G039082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082P03AtanDown_exact : rdn q11EdgeS001G039082P03AtanRatio = q11EdgeS001G039082P03AtanDown := by
  have hBridge1 : q11EdgeS001G039082P03AtanRatio = N3.frac (58253228962500000000) (741046089928901919797) := rfl
  have hInt2 : 0 < (741046089928901919797 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86432009385 : Int) * 741046089928901919797 ≤ (58253228962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313997947761178705155 rfl
  have hInt4 : (58253228962500000000 : Int) * 1099511627776 < ((86432009385 : Int)+1) * 741046089928901919797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427048142167723214641 rfl
  have hBridge5 : (rdn q11EdgeS001G039082P03AtanRatio) = N3.frac (86432009385) 1099511627776 := root129_rdn_cert (86432009385 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86432009385 : Int) * 1099511627776 = (86432009385 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082P03AtanRatio) = q11EdgeS001G039082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082P03AtanUp_exact : rup q11EdgeS001G039082P03AtanRatio = q11EdgeS001G039082P03AtanUp := by
  have hBridge1 : q11EdgeS001G039082P03AtanRatio = N3.frac (58253228962500000000) (741046089928901919797) := rfl
  have hInt2 : 0 < (741046089928901919797 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86432009386 : Int)-1) * 741046089928901919797 < (58253228962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313997947761178705154 rfl
  have hInt4 : (58253228962500000000 : Int) * 1099511627776 ≤ (86432009386 : Int) * 741046089928901919797 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 427048142167723214642 rfl
  have hBridge5 : (rup q11EdgeS001G039082P03AtanRatio) = N3.frac (86432009386) 1099511627776 := root129_rup_cert (86432009386 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P03AtanUp = N3.frac (43216004693) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86432009386 : Int) * 549755813888 = (43216004693 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082P03AtanRatio) = q11EdgeS001G039082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082P03AtanH0 : Rat := ((198425192672670835314790240896671411823056995936260304545965193154414454104097197050738200840552841993641689616623111631177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G039082P03AtanH1 : Rat := ((163863876662875477252817238362435640195832835717248147619327409793003319758803987771131578606934357 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G039082P03AtanH2 : Rat := ((135449598012982896185075795111633093703101320924994317753893873827474332877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G039082P03AtanH3 : Rat := ((15999641127969642401973434465349849057816743854311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G039082P03AtanH4 : Rat := ((13230949585543962369063911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G039082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P03AtanP1 : Rat := ((7470492246328728078225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G039082P03AtanP2 : Rat := ((55808254402457645634952750036113501719150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G039082P03AtanP3 : Rat := ((416915131794700945278142063287698211976872804536665368635557640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G039082P03AtanP4 : Rat := ((3114561259449433185647025234057065288324393976126358334269269022356595147353871437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G039082P03AtanP5 : Rat := ((23267305739432828579804028296672927616322799423515302614535834612594993660663132078286783510385252603994140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G039082P03AtanP6 : Rat := ((173818227119392859044470451930374527624937547783082662239977802664884996942997873055241130365818254644675099586388264556816650390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G039082P03AtanH6_exact : hsum (-q11EdgeS001G039082P03AtanDown ^ 2) 6 0 = q11EdgeS001G039082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86432009385 : Int) * (86432009385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7470492246328728078225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03AtanDown ^ 2) = (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) := pow_two q11EdgeS001G039082P03AtanDown
  have hBridge8 : (q11EdgeS001G039082P03AtanDown ^ 2) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P03AtanDown ^ 2)) = N3.frac (-7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082P03AtanH5_exact : hsum (-q11EdgeS001G039082P03AtanDown ^ 2) 5 1 = q11EdgeS001G039082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86432009385 : Int) * (86432009385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7470492246328728078225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03AtanDown ^ 2) = (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) := pow_two q11EdgeS001G039082P03AtanDown
  have hBridge8 : (q11EdgeS001G039082P03AtanDown ^ 2) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P03AtanDown ^ 2)) = N3.frac (-7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7470492246328728078225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH6)) = q11EdgeS001G039082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P03AtanDown ^ 2) 5 0 q11EdgeS001G039082P03AtanH6 q11EdgeS001G039082P03AtanH5 q11EdgeS001G039082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4349295011ec1285 : q11EdgeS001G039082P03AtanH4 = N3.frac (13230949585543962369063911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P03AtanH4_exact : hsum (-q11EdgeS001G039082P03AtanDown ^ 2) 4 2 = q11EdgeS001G039082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86432009385 : Int) * (86432009385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7470492246328728078225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03AtanDown ^ 2) = (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) := pow_two q11EdgeS001G039082P03AtanDown
  have hBridge8 : (q11EdgeS001G039082P03AtanDown ^ 2) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P03AtanDown ^ 2)) = N3.frac (-7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P03AtanH4 = N3.frac (13230949585543962369063911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4349295011ec1285
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7470492246328728078225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7470492246328728078225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH5) = N3.frac (-7470492246328728078225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7470492246328728078225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13230949585543962369063911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH5)) = N3.frac (13230949585543962369063911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13230949585543962369063911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13230949585543962369063911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH5)) = q11EdgeS001G039082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P03AtanDown ^ 2) 4 1 q11EdgeS001G039082P03AtanH5 q11EdgeS001G039082P03AtanH4 q11EdgeS001G039082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5a21477d3bb3f2ed : q11EdgeS001G039082P03AtanH3 = N3.frac (15999641127969642401973434465349849057816743854311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P03AtanH3_exact : hsum (-q11EdgeS001G039082P03AtanDown ^ 2) 3 3 = q11EdgeS001G039082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86432009385 : Int) * (86432009385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7470492246328728078225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03AtanDown ^ 2) = (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) := pow_two q11EdgeS001G039082P03AtanDown
  have hBridge8 : (q11EdgeS001G039082P03AtanDown ^ 2) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P03AtanDown ^ 2)) = N3.frac (-7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P03AtanH3 = N3.frac (15999641127969642401973434465349849057816743854311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a21477d3bb3f2ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P03AtanH4 = N3.frac (13230949585543962369063911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4349295011ec1285
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7470492246328728078225 : Int) * (13230949585543962369063911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-10982411810041385466728384932752022628359159775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH4) = N3.frac (-10982411810041385466728384932752022628359159775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-10982411810041385466728384932752022628359159775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15999641127969642401973434465349849057816743854311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH4)) = N3.frac (15999641127969642401973434465349849057816743854311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15999641127969642401973434465349849057816743854311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15999641127969642401973434465349849057816743854311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH4)) = q11EdgeS001G039082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P03AtanDown ^ 2) 3 2 q11EdgeS001G039082P03AtanH4 q11EdgeS001G039082P03AtanH3 q11EdgeS001G039082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0c96f6cf8dcf147d : q11EdgeS001G039082P03AtanH2 = N3.frac (135449598012982896185075795111633093703101320924994317753893873827474332877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P03AtanH2_exact : hsum (-q11EdgeS001G039082P03AtanDown ^ 2) 2 4 = q11EdgeS001G039082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86432009385 : Int) * (86432009385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7470492246328728078225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03AtanDown ^ 2) = (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) := pow_two q11EdgeS001G039082P03AtanDown
  have hBridge8 : (q11EdgeS001G039082P03AtanDown ^ 2) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P03AtanDown ^ 2)) = N3.frac (-7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P03AtanH2 = N3.frac (135449598012982896185075795111633093703101320924994317753893873827474332877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c96f6cf8dcf147d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P03AtanH3 = N3.frac (15999641127969642401973434465349849057816743854311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a21477d3bb3f2ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7470492246328728078225 : Int) * (15999641127969642401973434465349849057816743854311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-119525194990539438567622489114326403122987826885668404293960734411477975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH3) = N3.frac (-119525194990539438567622489114326403122987826885668404293960734411477975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-119525194990539438567622489114326403122987826885668404293960734411477975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135449598012982896185075795111633093703101320924994317753893873827474332877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH3)) = N3.frac (135449598012982896185075795111633093703101320924994317753893873827474332877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135449598012982896185075795111633093703101320924994317753893873827474332877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135449598012982896185075795111633093703101320924994317753893873827474332877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH3)) = q11EdgeS001G039082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P03AtanDown ^ 2) 2 3 q11EdgeS001G039082P03AtanH3 q11EdgeS001G039082P03AtanH2 q11EdgeS001G039082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3295e051e38d8002 : q11EdgeS001G039082P03AtanH1 = N3.frac (163863876662875477252817238362435640195832835717248147619327409793003319758803987771131578606934357) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P03AtanH1_exact : hsum (-q11EdgeS001G039082P03AtanDown ^ 2) 1 5 = q11EdgeS001G039082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86432009385 : Int) * (86432009385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7470492246328728078225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03AtanDown ^ 2) = (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) := pow_two q11EdgeS001G039082P03AtanDown
  have hBridge8 : (q11EdgeS001G039082P03AtanDown ^ 2) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P03AtanDown ^ 2)) = N3.frac (-7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P03AtanH1 = N3.frac (163863876662875477252817238362435640195832835717248147619327409793003319758803987771131578606934357) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3295e051e38d8002
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P03AtanH2 = N3.frac (135449598012982896185075795111633093703101320924994317753893873827474332877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c96f6cf8dcf147d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7470492246328728078225 : Int) * (135449598012982896185075795111633093703101320924994317753893873827474332877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-202375034344866363866477670873290876191804168071371888864931336435866375435111526878834029060665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH2) = N3.frac (-202375034344866363866477670873290876191804168071371888864931336435866375435111526878834029060665) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-202375034344866363866477670873290876191804168071371888864931336435866375435111526878834029060665 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163863876662875477252817238362435640195832835717248147619327409793003319758803987771131578606934357 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH2)) = N3.frac (163863876662875477252817238362435640195832835717248147619327409793003319758803987771131578606934357) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163863876662875477252817238362435640195832835717248147619327409793003319758803987771131578606934357 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163863876662875477252817238362435640195832835717248147619327409793003319758803987771131578606934357 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH2)) = q11EdgeS001G039082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P03AtanDown ^ 2) 1 4 q11EdgeS001G039082P03AtanH2 q11EdgeS001G039082P03AtanH1 q11EdgeS001G039082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_261eee385896da55 : q11EdgeS001G039082P03AtanH0 = N3.frac (198425192672670835314790240896671411823056995936260304545965193154414454104097197050738200840552841993641689616623111631177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P03AtanH0_exact : hsum (-q11EdgeS001G039082P03AtanDown ^ 2) 0 6 = q11EdgeS001G039082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86432009385 : Int) * (86432009385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7470492246328728078225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P03AtanDown ^ 2) = (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) := pow_two q11EdgeS001G039082P03AtanDown
  have hBridge8 : (q11EdgeS001G039082P03AtanDown ^ 2) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P03AtanDown ^ 2)) = N3.frac (-7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P03AtanH0 = N3.frac (198425192672670835314790240896671411823056995936260304545965193154414454104097197050738200840552841993641689616623111631177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_261eee385896da55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P03AtanH1 = N3.frac (163863876662875477252817238362435640195832835717248147619327409793003319758803987771131578606934357) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3295e051e38d8002
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7470492246328728078225 : Int) * (163863876662875477252817238362435640195832835717248147619327409793003319758803987771131578606934357 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-408047940021126088715535347560502500330350111589905941995577299215412791199574935744491362017771026922854625278445358775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH1) = N3.frac (-408047940021126088715535347560502500330350111589905941995577299215412791199574935744491362017771026922854625278445358775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-408047940021126088715535347560502500330350111589905941995577299215412791199574935744491362017771026922854625278445358775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198425192672670835314790240896671411823056995936260304545965193154414454104097197050738200840552841993641689616623111631177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH1)) = N3.frac (198425192672670835314790240896671411823056995936260304545965193154414454104097197050738200840552841993641689616623111631177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198425192672670835314790240896671411823056995936260304545965193154414454104097197050738200840552841993641689616623111631177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198425192672670835314790240896671411823056995936260304545965193154414454104097197050738200840552841993641689616623111631177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P03AtanDown ^ 2)) * q11EdgeS001G039082P03AtanH1)) = q11EdgeS001G039082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P03AtanDown ^ 2) 0 5 q11EdgeS001G039082P03AtanH1 q11EdgeS001G039082P03AtanH0 q11EdgeS001G039082P03AtanH1_exact hBridge33
theorem q11EdgeS001G039082P03AtanP0_exact : (q11EdgeS001G039082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G039082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d8bc678ec73cc33a : q11EdgeS001G039082P03AtanP1 = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P03AtanP1_exact : (q11EdgeS001G039082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G039082P03AtanP1 = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d8bc678ec73cc33a
  have hBridge2 : q11EdgeS001G039082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86432009385 : Int) * (86432009385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7470492246328728078225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P03AtanDown ^ 2) = (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) := pow_two q11EdgeS001G039082P03AtanDown
  have hBridge10 : (q11EdgeS001G039082P03AtanDown ^ 2) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7470492246328728078225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7470492246328728078225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P03AtanP0 * (q11EdgeS001G039082P03AtanDown ^ 2)) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7470492246328728078225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7470492246328728078225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P03AtanP0 * (q11EdgeS001G039082P03AtanDown ^ 2)) = q11EdgeS001G039082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P03AtanDown ^ 2) 0 q11EdgeS001G039082P03AtanP0 q11EdgeS001G039082P03AtanP1 q11EdgeS001G039082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2a9d59e81a86f35b : q11EdgeS001G039082P03AtanP2 = N3.frac (55808254402457645634952750036113501719150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P03AtanP2_exact : (q11EdgeS001G039082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G039082P03AtanP2 = N3.frac (55808254402457645634952750036113501719150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a9d59e81a86f35b
  have hBridge2 : q11EdgeS001G039082P03AtanP1 = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d8bc678ec73cc33a
  have hBridge3 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86432009385 : Int) * (86432009385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7470492246328728078225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P03AtanDown ^ 2) = (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) := pow_two q11EdgeS001G039082P03AtanDown
  have hBridge10 : (q11EdgeS001G039082P03AtanDown ^ 2) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7470492246328728078225 : Int) * (7470492246328728078225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (55808254402457645634952750036113501719150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P03AtanP1 * (q11EdgeS001G039082P03AtanDown ^ 2)) = N3.frac (55808254402457645634952750036113501719150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55808254402457645634952750036113501719150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (55808254402457645634952750036113501719150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P03AtanP1 * (q11EdgeS001G039082P03AtanDown ^ 2)) = q11EdgeS001G039082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P03AtanDown ^ 2) 1 q11EdgeS001G039082P03AtanP1 q11EdgeS001G039082P03AtanP2 q11EdgeS001G039082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4ae8978325b31f33 : q11EdgeS001G039082P03AtanP3 = N3.frac (416915131794700945278142063287698211976872804536665368635557640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P03AtanP3_exact : (q11EdgeS001G039082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G039082P03AtanP3 = N3.frac (416915131794700945278142063287698211976872804536665368635557640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4ae8978325b31f33
  have hBridge2 : q11EdgeS001G039082P03AtanP2 = N3.frac (55808254402457645634952750036113501719150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a9d59e81a86f35b
  have hBridge3 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86432009385 : Int) * (86432009385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7470492246328728078225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P03AtanDown ^ 2) = (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) := pow_two q11EdgeS001G039082P03AtanDown
  have hBridge10 : (q11EdgeS001G039082P03AtanDown ^ 2) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55808254402457645634952750036113501719150625 : Int) * (7470492246328728078225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (416915131794700945278142063287698211976872804536665368635557640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P03AtanP2 * (q11EdgeS001G039082P03AtanDown ^ 2)) = N3.frac (416915131794700945278142063287698211976872804536665368635557640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (416915131794700945278142063287698211976872804536665368635557640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (416915131794700945278142063287698211976872804536665368635557640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P03AtanP2 * (q11EdgeS001G039082P03AtanDown ^ 2)) = q11EdgeS001G039082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P03AtanDown ^ 2) 2 q11EdgeS001G039082P03AtanP2 q11EdgeS001G039082P03AtanP3 q11EdgeS001G039082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e924dd77fe4dc248 : q11EdgeS001G039082P03AtanP4 = N3.frac (3114561259449433185647025234057065288324393976126358334269269022356595147353871437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P03AtanP4_exact : (q11EdgeS001G039082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G039082P03AtanP4 = N3.frac (3114561259449433185647025234057065288324393976126358334269269022356595147353871437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e924dd77fe4dc248
  have hBridge2 : q11EdgeS001G039082P03AtanP3 = N3.frac (416915131794700945278142063287698211976872804536665368635557640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4ae8978325b31f33
  have hBridge3 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86432009385 : Int) * (86432009385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7470492246328728078225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P03AtanDown ^ 2) = (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) := pow_two q11EdgeS001G039082P03AtanDown
  have hBridge10 : (q11EdgeS001G039082P03AtanDown ^ 2) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (416915131794700945278142063287698211976872804536665368635557640625 : Int) * (7470492246328728078225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3114561259449433185647025234057065288324393976126358334269269022356595147353871437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P03AtanP3 * (q11EdgeS001G039082P03AtanDown ^ 2)) = N3.frac (3114561259449433185647025234057065288324393976126358334269269022356595147353871437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3114561259449433185647025234057065288324393976126358334269269022356595147353871437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3114561259449433185647025234057065288324393976126358334269269022356595147353871437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P03AtanP3 * (q11EdgeS001G039082P03AtanDown ^ 2)) = q11EdgeS001G039082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P03AtanDown ^ 2) 3 q11EdgeS001G039082P03AtanP3 q11EdgeS001G039082P03AtanP4 q11EdgeS001G039082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4dc060d5e7fc82bb : q11EdgeS001G039082P03AtanP5 = N3.frac (23267305739432828579804028296672927616322799423515302614535834612594993660663132078286783510385252603994140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P03AtanP5_exact : (q11EdgeS001G039082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G039082P03AtanP5 = N3.frac (23267305739432828579804028296672927616322799423515302614535834612594993660663132078286783510385252603994140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4dc060d5e7fc82bb
  have hBridge2 : q11EdgeS001G039082P03AtanP4 = N3.frac (3114561259449433185647025234057065288324393976126358334269269022356595147353871437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e924dd77fe4dc248
  have hBridge3 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86432009385 : Int) * (86432009385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7470492246328728078225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P03AtanDown ^ 2) = (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) := pow_two q11EdgeS001G039082P03AtanDown
  have hBridge10 : (q11EdgeS001G039082P03AtanDown ^ 2) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3114561259449433185647025234057065288324393976126358334269269022356595147353871437890625 : Int) * (7470492246328728078225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (23267305739432828579804028296672927616322799423515302614535834612594993660663132078286783510385252603994140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P03AtanP4 * (q11EdgeS001G039082P03AtanDown ^ 2)) = N3.frac (23267305739432828579804028296672927616322799423515302614535834612594993660663132078286783510385252603994140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23267305739432828579804028296672927616322799423515302614535834612594993660663132078286783510385252603994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (23267305739432828579804028296672927616322799423515302614535834612594993660663132078286783510385252603994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P03AtanP4 * (q11EdgeS001G039082P03AtanDown ^ 2)) = q11EdgeS001G039082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P03AtanDown ^ 2) 4 q11EdgeS001G039082P03AtanP4 q11EdgeS001G039082P03AtanP5 q11EdgeS001G039082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_339c4f7c112ff676 : q11EdgeS001G039082P03AtanP6 = N3.frac (173818227119392859044470451930374527624937547783082662239977802664884996942997873055241130365818254644675099586388264556816650390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P03AtanP6_exact : (q11EdgeS001G039082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G039082P03AtanP6 = N3.frac (173818227119392859044470451930374527624937547783082662239977802664884996942997873055241130365818254644675099586388264556816650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_339c4f7c112ff676
  have hBridge2 : q11EdgeS001G039082P03AtanP5 = N3.frac (23267305739432828579804028296672927616322799423515302614535834612594993660663132078286783510385252603994140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4dc060d5e7fc82bb
  have hBridge3 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86432009385 : Int) * (86432009385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7470492246328728078225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P03AtanDown ^ 2) = (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanDown) := pow_two q11EdgeS001G039082P03AtanDown
  have hBridge10 : (q11EdgeS001G039082P03AtanDown ^ 2) = N3.frac (7470492246328728078225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23267305739432828579804028296672927616322799423515302614535834612594993660663132078286783510385252603994140625 : Int) * (7470492246328728078225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (173818227119392859044470451930374527624937547783082662239977802664884996942997873055241130365818254644675099586388264556816650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P03AtanP5 * (q11EdgeS001G039082P03AtanDown ^ 2)) = N3.frac (173818227119392859044470451930374527624937547783082662239977802664884996942997873055241130365818254644675099586388264556816650390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173818227119392859044470451930374527624937547783082662239977802664884996942997873055241130365818254644675099586388264556816650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (173818227119392859044470451930374527624937547783082662239977802664884996942997873055241130365818254644675099586388264556816650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P03AtanP5 * (q11EdgeS001G039082P03AtanDown ^ 2)) = q11EdgeS001G039082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P03AtanDown ^ 2) 5 q11EdgeS001G039082P03AtanP5 q11EdgeS001G039082P03AtanP6 q11EdgeS001G039082P03AtanP5_exact hBridge19
def q11EdgeS001G039082P03AtanSeries : QI := ⟨((269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635 : Rat) / (1001 * 2 ^ 520)), ((269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G039082P03AtanShifted : QI := ⟨((269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635 : Rat) / (1001 * 2 ^ 520)), ((269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G039082P03AtanPositive : QI := ⟨((488992360526984577730066014141082472806022857515793484552206620197982411771008144690478569079976132779361593496012491250214479122846377861741041477635764452710137752809624923 : Rat) / (95462799072265625 * 2 ^ 520)), ((488992360527282809229611651763110492560547960209868727812855677777857986761449010098608502296740396724766004458242606122679857114796507397548658427690310215112382941122013861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G039082P03AtanValue : QI := ⟨((1640854193589 : Rat) / 1099511627776), ((1640854193591 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_27e26a3f50af838e : q11EdgeS001G039082P03AtanSeries.lo = N3.frac (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c36f6f6a9e7d7a76 : q11EdgeS001G039082P03AtanSeries.hi = N3.frac (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P03AtanSeries_exact : atser q11EdgeS001G039082P03AtanRatio = q11EdgeS001G039082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082P03AtanRatio q11EdgeS001G039082P03AtanDown q11EdgeS001G039082P03AtanUp q11EdgeS001G039082P03AtanH0 q11EdgeS001G039082P03AtanP6 q11EdgeS001G039082P03AtanSeries
    q11EdgeS001G039082P03AtanDown_exact q11EdgeS001G039082P03AtanUp_exact q11EdgeS001G039082P03AtanH0_exact q11EdgeS001G039082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P03AtanDown = N3.frac (86432009385) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082P03AtanUp = N3.frac (43216004693) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G039082P03AtanH0 = N3.frac (198425192672670835314790240896671411823056995936260304545965193154414454104097197050738200840552841993641689616623111631177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_261eee385896da55
  have hBridge7 : q11EdgeS001G039082P03AtanP6 = N3.frac (173818227119392859044470451930374527624937547783082662239977802664884996942997873055241130365818254644675099586388264556816650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_339c4f7c112ff676
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (86432009385 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86432009385 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (86432009385 : Int) * (198425192672670835314790240896671411823056995936260304545965193154414454104097197050738200840552841993641689616623111631177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (17150288115304718870943739530487514281951662232152757504319821738605687851304980702441598496228678127782860627271225836513793122596145 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanH0) = N3.frac (17150288115304718870943739530487514281951662232152757504319821738605687851304980702441598496228678127782860627271225836513793122596145) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (86432009385 : Int) * (173818227119392859044470451930374527624937547783082662239977802664884996942997873055241130365818254644675099586388264556816650390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15023458637667425108433652233601322538243543890026286606956546562123018065722888473945640003216411868652878047726520100428639592286763916015625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanP6) = N3.frac (15023458637667425108433652233601322538243543890026286606956546562123018065722888473945640003216411868652878047726520100428639592286763916015625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15023458637667425108433652233601322538243543890026286606956546562123018065722888473945640003216411868652878047726520100428639592286763916015625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15023458637667425108433652233601322538243543890026286606956546562123018065722888473945640003216411868652878047726520100428639592286763916015625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanP6) / (13 : Rat)) = N3.frac (15023458637667425108433652233601322538243543890026286606956546562123018065722888473945640003216411868652878047726520100428639592286763916015625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((17150288115304718870943739530487514281951662232152757504319821738605687851304980702441598496228678127782860627271225836513793122596145 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15023458637667425108433652233601322538243543890026286606956546562123018065722888473945640003216411868652878047726520100428639592286763916015625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanH0) - ((q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanP6) / (13 : Rat))) = N3.frac (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((17150288115304718870943739530487514281951662232152757504319821738605687851304980702441598496228678127782860627271225836513793122596145 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15023458637667425108433652233601322538243543890026286606956546562123018065722888473945640003216411868652878047726520100428639592286763916015625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (269534539513484441443057917099187416094325233725690925206321660953697530957310355194413651923843946087757852919571029951054164214393808487392899298818441992885 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanH0) + ((q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanP6) / (13 : Rat))) = N3.frac (269534539513484441443057917099187416094325233725690925206321660953697530957310355194413651923843946087757852919571029951054164214393808487392899298818441992885) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((43216004693 : Int) * 1099511627776 - (86432009385 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G039082P03AtanUp - q11EdgeS001G039082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((269534539513484441443057917099187416094325233725690925206321660953697530957310355194413651923843946087757852919571029951054164214393808487392899298818441992885 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanH0) + ((q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P03AtanUp - q11EdgeS001G039082P03AtanDown)) = N3.frac (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082P03AtanSeries.lo = N3.frac (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27e26a3f50af838e
  have hBridge52 : q11EdgeS001G039082P03AtanSeries.hi = N3.frac (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c36f6f6a9e7d7a76
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanH0) - ((q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanP6) / (13 : Rat))) = q11EdgeS001G039082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanH0) + ((q11EdgeS001G039082P03AtanDown * q11EdgeS001G039082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P03AtanUp - q11EdgeS001G039082P03AtanDown)) = q11EdgeS001G039082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0a92be03cac58b23 : q11EdgeS001G039082P03AtanShifted.lo = N3.frac (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09ccb5e27a5a3d67 : q11EdgeS001G039082P03AtanShifted.hi = N3.frac (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P03AtanShifted_exact : atanS q11EdgeS001G039082P03AtanReduced = q11EdgeS001G039082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082P03AtanReduced q11EdgeS001G039082P03AtanRatio q11EdgeS001G039082P03AtanIndex q11EdgeS001G039082P03AtanSeries q11EdgeS001G039082P03AtanShifted
    q11EdgeS001G039082P03AtanIndex_exact q11EdgeS001G039082P03AtanRatio_exact q11EdgeS001G039082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P03AtanSeries.lo = N3.frac (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27e26a3f50af838e
  have hBridge5 : q11EdgeS001G039082P03AtanSeries.hi = N3.frac (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c36f6f6a9e7d7a76
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082P03AtanSeries.lo) = N3.frac (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082P03AtanSeries.hi) = N3.frac (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082P03AtanShifted.lo = N3.frac (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a92be03cac58b23
  have hBridge17 : q11EdgeS001G039082P03AtanShifted.hi = N3.frac (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09ccb5e27a5a3d67
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082P03AtanSeries.lo) = q11EdgeS001G039082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082P03AtanSeries.hi) = q11EdgeS001G039082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c62b5551779fc740 : q11EdgeS001G039082P03AtanPositive.lo = N3.frac (488992360526984577730066014141082472806022857515793484552206620197982411771008144690478569079976132779361593496012491250214479122846377861741041477635764452710137752809624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2cbc6cc099acae20 : q11EdgeS001G039082P03AtanPositive.hi = N3.frac (488992360527282809229611651763110492560547960209868727812855677777857986761449010098608502296740396724766004458242606122679857114796507397548658427690310215112382941122013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P03AtanPositive_exact : atanP q11EdgeS001G039082P03AtanMagnitude = q11EdgeS001G039082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082P03AtanMagnitude q11EdgeS001G039082P03AtanReduced q11EdgeS001G039082P03AtanShifted q11EdgeS001G039082P03AtanPositive
    q11EdgeS001G039082P03AtanReduced_exact q11EdgeS001G039082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P03AtanMagnitude = N3.frac (741046089928901919797) (58253228962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (58253228962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58253228962499999999 rfl
  have hInt7 : (1 : Int) * 58253228962500000000 < (741046089928901919797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682792860966401919796 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082P03AtanShifted.lo = N3.frac (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a92be03cac58b23
  have hBridge24 : q11EdgeS001G039082P03AtanShifted.hi = N3.frac (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09ccb5e27a5a3d67
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (269534539516609311741924225322800394921348193197745271947129297075707547073895352304972237309584372496924408382702016709106692243912151911047866872410038459061 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (488992360526984577730066014141082472806022857515793484552206620197982411771008144690478569079976132779361593496012491250214479122846377861741041477635764452710137752809624923 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P03AtanShifted.hi) = N3.frac (488992360526984577730066014141082472806022857515793484552206620197982411771008144690478569079976132779361593496012491250214479122846377861741041477635764452710137752809624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (269534539513482127830427716315720717311881259122020035700562596905560059649139788249631530599018958459197357592143257407834814330298342476895687137175375586635 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (488992360527282809229611651763110492560547960209868727812855677777857986761449010098608502296740396724766004458242606122679857114796507397548658427690310215112382941122013861 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P03AtanShifted.lo) = N3.frac (488992360527282809229611651763110492560547960209868727812855677777857986761449010098608502296740396724766004458242606122679857114796507397548658427690310215112382941122013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082P03AtanPositive.lo = N3.frac (488992360526984577730066014141082472806022857515793484552206620197982411771008144690478569079976132779361593496012491250214479122846377861741041477635764452710137752809624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c62b5551779fc740
  have hBridge46 : q11EdgeS001G039082P03AtanPositive.hi = N3.frac (488992360527282809229611651763110492560547960209868727812855677777857986761449010098608502296740396724766004458242606122679857114796507397548658427690310215112382941122013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cbc6cc099acae20
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (488992360526984577730066014141082472806022857515793484552206620197982411771008144690478569079976132779361593496012491250214479122846377861741041477635764452710137752809624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (488992360526984577730066014141082472806022857515793484552206620197982411771008144690478569079976132779361593496012491250214479122846377861741041477635764452710137752809624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P03AtanShifted.hi) = q11EdgeS001G039082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (488992360527282809229611651763110492560547960209868727812855677777857986761449010098608502296740396724766004458242606122679857114796507397548658427690310215112382941122013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (488992360527282809229611651763110492560547960209868727812855677777857986761449010098608502296740396724766004458242606122679857114796507397548658427690310215112382941122013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P03AtanShifted.lo) = q11EdgeS001G039082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082P03AtanValue_exact : atanI q11EdgeS001G039082P03AtanArgument = q11EdgeS001G039082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082P03AtanArgument q11EdgeS001G039082P03AtanMagnitude q11EdgeS001G039082P03AtanPositive q11EdgeS001G039082P03AtanValue
    q11EdgeS001G039082P03AtanMagnitude_exact q11EdgeS001G039082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P03AtanArgument = N3.frac (741046089928901919797) (58253228962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (58253228962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58253228962499999999 rfl
  have hInt7 : (0 : Int) * 58253228962500000000 ≤ (741046089928901919797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741046089928901919797 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P03AtanPositive.lo = N3.frac (488992360526984577730066014141082472806022857515793484552206620197982411771008144690478569079976132779361593496012491250214479122846377861741041477635764452710137752809624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c62b5551779fc740
  have hBridge10 : q11EdgeS001G039082P03AtanPositive.hi = N3.frac (488992360527282809229611651763110492560547960209868727812855677777857986761449010098608502296740396724766004458242606122679857114796507397548658427690310215112382941122013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cbc6cc099acae20
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1640854193589 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (488992360526984577730066014141082472806022857515793484552206620197982411771008144690478569079976132779361593496012491250214479122846377861741041477635764452710137752809624923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 308302797951315181946290982828683910678055068531832237297732066262506569457958673560445859437574845065289612521204886027048602875641059104406783602023888888901416527748661248 rfl
  have hInt13 : (488992360526984577730066014141082472806022857515793484552206620197982411771008144690478569079976132779361593496012491250214479122846377861741041477635764452710137752809624923 : Int) * 1099511627776 < ((1640854193589 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19363601899088619242029305823758764458830800277078548129545399683916423562149249383369476804248161065514144559963877080974044504602068740231402009672648711098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G039082P03AtanPositive.lo) = N3.frac (1640854193589) 1099511627776 := root129_rdn_cert (1640854193589 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1640854193591 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (488992360527282809229611651763110492560547960209868727812855677777857986761449010098608502296740396724766004458242606122679857114796507397548658427690310215112382941122013861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 308545399620412806953824528756020840557402868262340597799799197599675141200924205891278225473863730626577913951910521051239106025286122793730701197502898367319828135344603135 rfl
  have hInt17 : (488992360527282809229611651763110492560547960209868727812855677777857986761449010098608502296740396724766004458242606122679857114796507397548658427690310215112382941122013861 : Int) * 1099511627776 ≤ (1640854193591 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19121000229990994234495759896421834579483000546570187627478268346747851819183717052537110767959275504225843129258242056783541354957005050907484414193639232680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G039082P03AtanPositive.hi) = N3.frac (1640854193591) 1099511627776 := root129_rup_cert (1640854193591 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082P03AtanValue.lo = N3.frac (1640854193589) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G039082P03AtanValue.hi = N3.frac (1640854193591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1640854193589 : Int) * 1099511627776 = (1640854193589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082P03AtanPositive.lo) = q11EdgeS001G039082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1640854193591 : Int) * 1099511627776 = (1640854193591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082P03AtanPositive.hi) = q11EdgeS001G039082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082P03 : EV := ⟨⟨((-299590441197 : Rat) / 549755813888), ((-599180882387 : Rat) / 1099511627776)⟩, ⟨((1264737770317 : Rat) / 2199023255552), ((1264737770323 : Rat) / 2199023255552)⟩, ⟨((1640854193589 : Rat) / 1099511627776), ((1640854193591 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G039082P03AtU_exact : edge q11EdgeS001G039082P03U q11EdgeS001G039082Y = q11EdgeS001G039082P03 := by
  refine q11Edge082_exact q11EdgeS001G039082P03U q11EdgeS001G039082Y q11EdgeS001G039082P03LogArgument q11EdgeS001G039082P03AtanArgument q11EdgeS001G039082P03LogValue q11EdgeS001G039082P03AtanValue q11EdgeS001G039082P03
    q11EdgeS001G039082P03LogArgument_exact q11EdgeS001G039082P03AtanArgument_exact q11EdgeS001G039082P03LogValue_exact q11EdgeS001G039082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P03U = N3.frac (2223138269786705759391) (1254659094702391951250) := rfl
  have hBridge5 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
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
  have hInt17 : 0 < (1254659094702391951250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254659094702391951249 rfl
  have hInt18 : (0 : Int) * 1254659094702391951250 ≤ (2223138269786705759391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2223138269786705759391 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082P03LogValue.lo = N3.frac (1264737770317) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G039082P03LogValue.hi = N3.frac (1264737770323) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1264737770317 : Int) * (2199023255552 : Int) = (1264737770317 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P03LogValue.lo) = N3.frac (1264737770317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1264737770323 : Int) * (2199023255552 : Int) = (1264737770323 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P03LogValue.hi) = N3.frac (1264737770323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082P03AtanValue.lo = N3.frac (1640854193589) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G039082P03AtanValue.hi = N3.frac (1640854193591) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1264737770317 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-934285485235 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P03LogValue.lo) - (1 : Rat)) = N3.frac (-934285485235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254659094702391951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (551804905408075805039859335168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2223138269786705759391 : Int) * (-934285485235 : Int) * (551804905408075805039859335168000 : Int) = (-415409163426434146072957918618377 : Int) * 1254659094702391951250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P03LogValue.lo) - (1 : Rat))) = N3.frac (-415409163426434146072957918618377) (551804905408075805039859335168000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (1640854193589 : Int) * (8621951647001184453747802112 : Int) = (1792219781872843436651484375 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082P03AtanValue.lo) = N3.frac (1792219781872843436651484375) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (551804905408075805039859335168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (551804905408075805039859335168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-415409163426434146072957918618377 : Int) * 8621951647001184453747802112 + (1792219781872843436651484375 : Int) * 551804905408075805039859335168000) * (551804905408075805039859335168000 : Int) = (-300707097386572166127262918618377 : Int) * 551804905408075805039859335168000 * 8621951647001184453747802112 := rfl
  have hBridge57 : ((q11EdgeS001G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P03AtanValue.lo)) = N3.frac (-300707097386572166127262918618377) (551804905408075805039859335168000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1264737770323 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-934285485229 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P03LogValue.hi) - (1 : Rat)) = N3.frac (-934285485229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254659094702391951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2223138269786705759391 : Int) * (-934285485229 : Int) * (2759024527040379025199296675840000 : Int) = (-2077045817118831900746069358535539 : Int) * 1254659094702391951250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2077045817118831900746069358535539) (2759024527040379025199296675840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (1640854193591 : Int) * (8621951647001184453747802112 : Int) = (1792219781875027932737578125 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082P03AtanValue.hi) = N3.frac (1792219781875027932737578125) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2077045817118831900746069358535539 : Int) * 8621951647001184453747802112 + (1792219781875027932737578125 : Int) * 2759024527040379025199296675840000) * (2759024527040379025199296675840000 : Int) = (-1503535486918822962270044358535539 : Int) * 2759024527040379025199296675840000 * 8621951647001184453747802112 := rfl
  have hBridge77 : ((q11EdgeS001G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P03AtanValue.hi)) = N3.frac (-1503535486918822962270044358535539) (2759024527040379025199296675840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (551804905408075805039859335168000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-599180882394 : Int) * 551804905408075805039859335168000 ≤ (-300707097386572166127262918618377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 442445613943687165984124014952448 rfl
  have hInt80 : (-300707097386572166127262918618377 : Int) * 1099511627776 < ((-599180882394 : Int)+1) * 551804905408075805039859335168000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109359291464388639055735320215551 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P03AtanValue.lo))) = N3.frac (-599180882394) 1099511627776 := root129_rdn_cert (-599180882394 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2759024527040379025199296675840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-599180882387 : Int)-1) * 2759024527040379025199296675840000 < (-1503535486918822962270044358535539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1092880405379165049670155670388735 rfl
  have hInt84 : (-1503535486918822962270044358535539 : Int) * 1099511627776 ≤ (-599180882387 : Int) * 2759024527040379025199296675840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1666144121661213975529141005451264 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P03AtanValue.hi))) = N3.frac (-599180882387) 1099511627776 := root129_rup_cert (-599180882387 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082P03.g.lo = N3.frac (-299590441197) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-599180882394 : Int) * 549755813888 = (-299590441197 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P03AtanValue.lo))) = q11EdgeS001G039082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082P03.g.hi = N3.frac (-599180882387) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-599180882387 : Int) * 1099511627776 = (-599180882387 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P03AtanValue.hi))) = q11EdgeS001G039082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082P03.l.lo = N3.frac (1264737770317) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1264737770317 : Int) * 2199023255552 = (1264737770317 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P03LogValue.lo) = q11EdgeS001G039082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082P03.l.hi = N3.frac (1264737770323) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1264737770323 : Int) * 2199023255552 = (1264737770323 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P03LogValue.hi) = q11EdgeS001G039082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082P03.a.lo = N3.frac (1640854193589) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1640854193589 : Int) * 1099511627776 = (1640854193589 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G039082P03AtanValue.lo = q11EdgeS001G039082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082P03.a.hi = N3.frac (1640854193591) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1640854193591 : Int) * 1099511627776 = (1640854193591 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G039082P03AtanValue.hi = q11EdgeS001G039082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082P03_exact : edge (q11EdgeS001G039082X - pinnedEdge 3) q11EdgeS001G039082Y = q11EdgeS001G039082P03 := by
  rw [q11EdgeS001G039082P03U_exact]
  exact q11EdgeS001G039082P03AtU_exact

end Li2Lean.P0.Q11Data
end
