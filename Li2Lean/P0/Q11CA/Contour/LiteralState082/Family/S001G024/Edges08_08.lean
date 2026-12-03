/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G024.Coordinates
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
def q11EdgeS001G024082P08U : Rat := ((1441209495522249454679 : Rat) / 1253064208311491605000)
def q11EdgeS001G024082P08LogArgument : Rat := ((2097171078491363178182263447122512874993041 : Rat) / 1570169910151305226732974699985476025000000)
def q11EdgeS001G024082P08AtanArgument : Rat := ((1441209495522249454679 : Rat) / 141726033275000000000)
theorem q11EdgeS001G024082P08U_exact : q11EdgeS001G024082X - pinnedEdge 8 = q11EdgeS001G024082P08U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007539755911613960929 : Int) * 32 - (40 : Int) * 1253064208311491605000) * (1253064208311491605000 : Int) = (1441209495522249454679 : Int) * 1253064208311491605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G024082X - pinnedEdge 8) = N3.frac (1441209495522249454679) (1253064208311491605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082P08U = N3.frac (1441209495522249454679) (1253064208311491605000) := rfl
  have hInt9 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1441209495522249454679 : Int) * 1253064208311491605000 = (1441209495522249454679 : Int) * 1253064208311491605000 := rfl
  have hBridge12 : (q11EdgeS001G024082X - pinnedEdge 8) = q11EdgeS001G024082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G024082P08LogArgument_exact : q11EdgeS001G024082P08U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082P08LogArgument := by
  have hBridge1 : q11EdgeS001G024082P08U = N3.frac (1441209495522249454679) (1253064208311491605000) := rfl
  have hInt2 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1441209495522249454679 : Int) * (1441209495522249454679 : Int) * (1570169910151305226732974699985476025000000 : Int) = (2077084809983496770956638447122512874993041 : Int) * 1253064208311491605000 * 1253064208311491605000 := rfl
  have hBridge6 : (q11EdgeS001G024082P08U * q11EdgeS001G024082P08U) = N3.frac (2077084809983496770956638447122512874993041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08U ^ 2) = (q11EdgeS001G024082P08U * q11EdgeS001G024082P08U) := pow_two q11EdgeS001G024082P08U
  have hBridge8 : (q11EdgeS001G024082P08U ^ 2) = N3.frac (2077084809983496770956638447122512874993041) (1570169910151305226732974699985476025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt10 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28345206655000000 : Int) * (28345206655000000 : Int) * (62806796406052209069318987999419041 : Int) = (803450740314656289025000000000000 : Int) * 250612841662298321 * 250612841662298321 := rfl
  have hBridge14 : (q11EdgeS001G024082Y * q11EdgeS001G024082Y) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G024082Y ^ 2) = (q11EdgeS001G024082Y * q11EdgeS001G024082Y) := pow_two q11EdgeS001G024082Y
  have hBridge16 : (q11EdgeS001G024082Y ^ 2) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := hBridge15.trans hBridge14
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2077084809983496770956638447122512874993041 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 1570169910151305226732974699985476025000000) * (1570169910151305226732974699985476025000000 : Int) = (2097171078491363178182263447122512874993041 : Int) * 1570169910151305226732974699985476025000000 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082P08U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (2097171078491363178182263447122512874993041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082P08LogArgument = N3.frac (2097171078491363178182263447122512874993041) (1570169910151305226732974699985476025000000) := rfl
  have hInt23 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2097171078491363178182263447122512874993041 : Int) * 1570169910151305226732974699985476025000000 = (2097171078491363178182263447122512874993041 : Int) * 1570169910151305226732974699985476025000000 := rfl
  have hBridge26 : ((q11EdgeS001G024082P08U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082P08AtanArgument_exact : q11EdgeS001G024082P08U / q11EdgeS001G024082Y = q11EdgeS001G024082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G024082P08U = N3.frac (1441209495522249454679) (1253064208311491605000) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1441209495522249454679 : Int) * 250612841662298321 * (141726033275000000000 : Int) = (1441209495522249454679 : Int) * 1253064208311491605000 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082P08U / q11EdgeS001G024082Y) = N3.frac (1441209495522249454679) (141726033275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082P08AtanArgument = N3.frac (1441209495522249454679) (141726033275000000000) := rfl
  have hInt10 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1441209495522249454679 : Int) * 141726033275000000000 = (1441209495522249454679 : Int) * 141726033275000000000 := rfl
  have hBridge13 : (q11EdgeS001G024082P08U / q11EdgeS001G024082Y) = q11EdgeS001G024082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082P08LogK : Int := 1
def q11EdgeS001G024082P08LogDown : Rat := ((367136061411 : Rat) / 549755813888)
def q11EdgeS001G024082P08LogUp : Rat := ((734272122823 : Rat) / 1099511627776)
def q11EdgeS001G024082P08LogY : Rat := ((-182619752477 : Rat) / 916891875299)
theorem q11EdgeS001G024082P08LogK_exact : logRed q11EdgeS001G024082P08LogArgument = q11EdgeS001G024082P08LogK := by
  have hBridge1 : q11EdgeS001G024082P08LogArgument = N3.frac (2097171078491363178182263447122512874993041) (1570169910151305226732974699985476025000000) := rfl
  have hInt2 : (1570169910151305226732974699985476025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (75946971051943653476021469799610366144561 : Int) * 2097171078491363178182263447122512874993041 + (-101437296791535775663120699310328471158595 : Int) * 1570169910151305226732974699985476025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082P08LogArgument.num = (2097171078491363178182263447122512874993041 : Int) ∧ q11EdgeS001G024082P08LogArgument.den = (1570169910151305226732974699985476025000000 : Nat) := N3.canonical hInt2 (75946971051943653476021469799610366144561) (-101437296791535775663120699310328471158595) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2097171078491363178182263447122512874993041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2097171078491363178182263447122512874993041 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2097171078491363178182263447122512874993041 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570169910151305226732974699985476025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570169910151305226732974699985476025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570169910151305226732974699985476025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2097171078491363178182263447122512874993041 : Int) * 1 * (1570169910151305226732974699985476025000000 : Int) = (2097171078491363178182263447122512874993041 : Int) * 1570169910151305226732974699985476025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G024082P08LogArgument / pow2z (0 : Int)) = N3.frac (2097171078491363178182263447122512874993041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt41 : (4 : Int) * 1570169910151305226732974699985476025000000 < (2097171078491363178182263447122512874993041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10833594868868627614891541425634524979122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G024082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G024082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2097171078491363178182263447122512874993041 : Int) - (Nat.log2 1570169910151305226732974699985476025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G024082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G024082P08LogDown_exact : rdn (q11EdgeS001G024082P08LogArgument / pow2z q11EdgeS001G024082P08LogK) = q11EdgeS001G024082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G024082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P08LogArgument = N3.frac (2097171078491363178182263447122512874993041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3140339820302610453465949399970952050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2097171078491363178182263447122512874993041 : Int) * 1 * (3140339820302610453465949399970952050000000 : Int) = (2097171078491363178182263447122512874993041 : Int) * 1570169910151305226732974699985476025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P08LogArgument / pow2z q11EdgeS001G024082P08LogK) = N3.frac (2097171078491363178182263447122512874993041) (3140339820302610453465949399970952050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3140339820302610453465949399970952050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734272122822 : Int) * 3140339820302610453465949399970952050000000 ≤ (2097171078491363178182263447122512874993041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 732398305798498147430927589243429482306816 rfl
  have hInt18 : (2097171078491363178182263447122512874993041 : Int) * 1099511627776 < ((734272122822 : Int)+1) * 3140339820302610453465949399970952050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2407941514504112306035021810727522567693183 rfl
  have hBridge19 : (rdn (q11EdgeS001G024082P08LogArgument / pow2z q11EdgeS001G024082P08LogK)) = N3.frac (734272122822) 1099511627776 := root129_rdn_cert (734272122822 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P08LogDown = N3.frac (367136061411) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734272122822 : Int) * 549755813888 = (367136061411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G024082P08LogArgument / pow2z q11EdgeS001G024082P08LogK)) = q11EdgeS001G024082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P08LogUp_exact : rup (q11EdgeS001G024082P08LogArgument / pow2z q11EdgeS001G024082P08LogK) = q11EdgeS001G024082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G024082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P08LogArgument = N3.frac (2097171078491363178182263447122512874993041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3140339820302610453465949399970952050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2097171078491363178182263447122512874993041 : Int) * 1 * (3140339820302610453465949399970952050000000 : Int) = (2097171078491363178182263447122512874993041 : Int) * 1570169910151305226732974699985476025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P08LogArgument / pow2z q11EdgeS001G024082P08LogK) = N3.frac (2097171078491363178182263447122512874993041) (3140339820302610453465949399970952050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3140339820302610453465949399970952050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734272122823 : Int)-1) * 3140339820302610453465949399970952050000000 < (2097171078491363178182263447122512874993041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732398305798498147430927589243429482306815 rfl
  have hInt18 : (2097171078491363178182263447122512874993041 : Int) * 1099511627776 ≤ (734272122823 : Int) * 3140339820302610453465949399970952050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2407941514504112306035021810727522567693184 rfl
  have hBridge19 : (rup (q11EdgeS001G024082P08LogArgument / pow2z q11EdgeS001G024082P08LogK)) = N3.frac (734272122823) 1099511627776 := root129_rup_cert (734272122823 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P08LogUp = N3.frac (734272122823) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734272122823 : Int) * 1099511627776 = (734272122823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G024082P08LogArgument / pow2z q11EdgeS001G024082P08LogK)) = q11EdgeS001G024082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P08LogY_exact : logCoordinate q11EdgeS001G024082P08LogDown = q11EdgeS001G024082P08LogY := by
  have hBridge1 : q11EdgeS001G024082P08LogDown = N3.frac (367136061411) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367136061411 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182619752477 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082P08LogDown - (1 : Rat)) = N3.frac (-182619752477) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367136061411 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (916891875299 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082P08LogDown + (1 : Rat)) = N3.frac (916891875299) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182619752477 : Int) * 549755813888 * (916891875299 : Int) = (-182619752477 : Int) * 549755813888 * (916891875299 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082P08LogDown - (1 : Rat)) / (q11EdgeS001G024082P08LogDown + (1 : Rat))) = N3.frac (-182619752477) (916891875299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082P08LogDown = ((q11EdgeS001G024082P08LogDown - (1 : Rat)) / (q11EdgeS001G024082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082P08LogDown = N3.frac (-182619752477) (916891875299) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hInt23 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182619752477 : Int) * 916891875299 = (-182619752477 : Int) * 916891875299 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082P08LogDown = q11EdgeS001G024082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082P08LogH0 : Rat := ((1474784125003010492954270078602188151343485676813530723835103333881498701442621654360430740238147990954382700914754546633548 : Rat) / 1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465)
def q11EdgeS001G024082P08LogH1 : Rat := ((591068742113274711814097648623552135094202556792099298757841832313318544472972922513407274508940227 : Rat) / 1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465)
def q11EdgeS001G024082P08LogH2 : Rat := ((423796986790426860706665181064320541060542118852146446255342650807352911968 : Rat) / 2058789693105413835563026623990721452690222045352454946562516040605240266465)
def q11EdgeS001G024082P08LogH3 : Rat := ((72198246218935089755247975838515006656149668477215 : Rat) / 489785283979800223804099544444975935450058051889093)
def q11EdgeS001G024082P08LogH4 : Rat := ((9547747586835333358453172 : Rat) / 83228380387942379667600699)
def q11EdgeS001G024082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P08LogP1 : Rat := ((33349973994760747635529 : Rat) / 840690710989316966339401)
def q11EdgeS001G024082P08LogP2 : Rat := ((1112220765451218139758357017830614964223109841 : Rat) / 706760871543723266672582315216415491269925038801)
def q11EdgeS001G024082P08LogP3 : Rat := ((37092533604231017954065532681432367322600417638216210693960001140889 : Rat) / 594167299597522030465519949203671414917813000101718599296541425860098201)
def q11EdgeS001G024082P08LogP4 : Rat := ((1237035031100893594371431324676362637998694885329646799274731619759566635150299449151045281 : Rat) / 499510929545243300368594088564204794834639059249837059973325497940085809313484459153721355517601)
def q11EdgeS001G024082P08LogP5 : Rat := ((41255086117822854037424967234270752847004657819698196975620072172583998766780715523668194424744391177899563388649 : Rat) / 419934198506325204780690996667913516327212629395714842707101961439978647037209452515942057297170880158022562702595297001)
def q11EdgeS001G024082P08LogP6 : Rat := ((1375856049181007311264659568103481248101628572928761148592003982729666907416590540895014656796026599825678422474190404842662181627710321 : Rat) / 353034779911011503226419978589563041294508592210966359178595185223060623636632790060665751920688056381771406164665935267420916068721765363436401)
theorem q11EdgeS001G024082P08LogH6_exact : hsum (q11EdgeS001G024082P08LogY ^ 2) 6 0 = q11EdgeS001G024082P08LogH6 := by
  have hBridge1 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hInt2 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182619752477 : Int) * (-182619752477 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 916891875299 * 916891875299 := rfl
  have hBridge6 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08LogY ^ 2) = (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) := pow_two q11EdgeS001G024082P08LogY
  have hBridge8 : (q11EdgeS001G024082P08LogY ^ 2) = N3.frac (33349973994760747635529) (840690710989316966339401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082P08LogH5_exact : hsum (q11EdgeS001G024082P08LogY ^ 2) 5 1 = q11EdgeS001G024082P08LogH5 := by
  have hBridge1 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hInt2 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182619752477 : Int) * (-182619752477 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 916891875299 * 916891875299 := rfl
  have hBridge6 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08LogY ^ 2) = (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) := pow_two q11EdgeS001G024082P08LogY
  have hBridge8 : (q11EdgeS001G024082P08LogY ^ 2) = N3.frac (33349973994760747635529) (840690710989316966339401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33349973994760747635529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 840690710989316966339401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH6)) = q11EdgeS001G024082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P08LogY ^ 2) 5 0 q11EdgeS001G024082P08LogH6 q11EdgeS001G024082P08LogH5 q11EdgeS001G024082P08LogH6_exact hBridge32
theorem q11EdgeS001G024082P08LogH4_exact : hsum (q11EdgeS001G024082P08LogY ^ 2) 4 2 = q11EdgeS001G024082P08LogH4 := by
  have hBridge1 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hInt2 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182619752477 : Int) * (-182619752477 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 916891875299 * 916891875299 := rfl
  have hBridge6 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08LogY ^ 2) = (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) := pow_two q11EdgeS001G024082P08LogY
  have hBridge8 : (q11EdgeS001G024082P08LogY ^ 2) = N3.frac (33349973994760747635529) (840690710989316966339401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P08LogH4 = N3.frac (9547747586835333358453172) (83228380387942379667600699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9247597820882486629733411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33349973994760747635529 : Int) * (1 : Int) * (9247597820882486629733411 : Int) = (33349973994760747635529 : Int) * 840690710989316966339401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH5) = N3.frac (33349973994760747635529) (9247597820882486629733411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9247597820882486629733411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83228380387942379667600699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9247597820882486629733411 + (33349973994760747635529 : Int) * 9) * (83228380387942379667600699 : Int) = (9547747586835333358453172 : Int) * 9 * 9247597820882486629733411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH5)) = N3.frac (9547747586835333358453172) (83228380387942379667600699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83228380387942379667600699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83228380387942379667600699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9547747586835333358453172 : Int) * 83228380387942379667600699 = (9547747586835333358453172 : Int) * 83228380387942379667600699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH5)) = q11EdgeS001G024082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P08LogY ^ 2) 4 1 q11EdgeS001G024082P08LogH5 q11EdgeS001G024082P08LogH4 q11EdgeS001G024082P08LogH5_exact hBridge32
theorem q11EdgeS001G024082P08LogH3_exact : hsum (q11EdgeS001G024082P08LogY ^ 2) 3 3 = q11EdgeS001G024082P08LogH3 := by
  have hBridge1 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hInt2 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182619752477 : Int) * (-182619752477 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 916891875299 * 916891875299 := rfl
  have hBridge6 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08LogY ^ 2) = (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) := pow_two q11EdgeS001G024082P08LogY
  have hBridge8 : (q11EdgeS001G024082P08LogY ^ 2) = N3.frac (33349973994760747635529) (840690710989316966339401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P08LogH3 = N3.frac (72198246218935089755247975838515006656149668477215) (489785283979800223804099544444975935450058051889093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P08LogH4 = N3.frac (9547747586835333358453172) (83228380387942379667600699) := rfl
  have hInt19 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83228380387942379667600699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69969326282828603400585649206425133635722578841299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33349973994760747635529 : Int) * (9547747586835333358453172 : Int) * (69969326282828603400585649206425133635722578841299 : Int) = (318417133729498050666046661727124717203869947988 : Int) * 840690710989316966339401 * 83228380387942379667600699 := rfl
  have hBridge23 : ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH4) = N3.frac (318417133729498050666046661727124717203869947988) (69969326282828603400585649206425133635722578841299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69969326282828603400585649206425133635722578841299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (489785283979800223804099544444975935450058051889093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69969326282828603400585649206425133635722578841299 + (318417133729498050666046661727124717203869947988 : Int) * 7) * (489785283979800223804099544444975935450058051889093 : Int) = (72198246218935089755247975838515006656149668477215 : Int) * 7 * 69969326282828603400585649206425133635722578841299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH4)) = N3.frac (72198246218935089755247975838515006656149668477215) (489785283979800223804099544444975935450058051889093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (489785283979800223804099544444975935450058051889093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (489785283979800223804099544444975935450058051889093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72198246218935089755247975838515006656149668477215 : Int) * 489785283979800223804099544444975935450058051889093 = (72198246218935089755247975838515006656149668477215 : Int) * 489785283979800223804099544444975935450058051889093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH4)) = q11EdgeS001G024082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P08LogY ^ 2) 3 2 q11EdgeS001G024082P08LogH4 q11EdgeS001G024082P08LogH3 q11EdgeS001G024082P08LogH4_exact hBridge32
theorem q11EdgeS001G024082P08LogH2_exact : hsum (q11EdgeS001G024082P08LogY ^ 2) 2 4 = q11EdgeS001G024082P08LogH2 := by
  have hBridge1 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hInt2 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182619752477 : Int) * (-182619752477 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 916891875299 * 916891875299 := rfl
  have hBridge6 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08LogY ^ 2) = (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) := pow_two q11EdgeS001G024082P08LogY
  have hBridge8 : (q11EdgeS001G024082P08LogY ^ 2) = N3.frac (33349973994760747635529) (840690710989316966339401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P08LogH2 = N3.frac (423796986790426860706665181064320541060542118852146446255342650807352911968) (2058789693105413835563026623990721452690222045352454946562516040605240266465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P08LogH3 = N3.frac (72198246218935089755247975838515006656149668477215) (489785283979800223804099544444975935450058051889093) := rfl
  have hInt19 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (489785283979800223804099544444975935450058051889093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (411757938621082767112605324798144290538044409070490989312503208121048053293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33349973994760747635529 : Int) * (72198246218935089755247975838515006656149668477215 : Int) * (411757938621082767112605324798144290538044409070490989312503208121048053293 : Int) = (2407809633868818718811971253235250104499541956331091388567888537260971735 : Int) * 840690710989316966339401 * 489785283979800223804099544444975935450058051889093 := rfl
  have hBridge23 : ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH3) = N3.frac (2407809633868818718811971253235250104499541956331091388567888537260971735) (411757938621082767112605324798144290538044409070490989312503208121048053293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (411757938621082767112605324798144290538044409070490989312503208121048053293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2058789693105413835563026623990721452690222045352454946562516040605240266465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 411757938621082767112605324798144290538044409070490989312503208121048053293 + (2407809633868818718811971253235250104499541956331091388567888537260971735 : Int) * 5) * (2058789693105413835563026623990721452690222045352454946562516040605240266465 : Int) = (423796986790426860706665181064320541060542118852146446255342650807352911968 : Int) * 5 * 411757938621082767112605324798144290538044409070490989312503208121048053293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH3)) = N3.frac (423796986790426860706665181064320541060542118852146446255342650807352911968) (2058789693105413835563026623990721452690222045352454946562516040605240266465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2058789693105413835563026623990721452690222045352454946562516040605240266465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2058789693105413835563026623990721452690222045352454946562516040605240266465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (423796986790426860706665181064320541060542118852146446255342650807352911968 : Int) * 2058789693105413835563026623990721452690222045352454946562516040605240266465 = (423796986790426860706665181064320541060542118852146446255342650807352911968 : Int) * 2058789693105413835563026623990721452690222045352454946562516040605240266465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH3)) = q11EdgeS001G024082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P08LogY ^ 2) 2 3 q11EdgeS001G024082P08LogH3 q11EdgeS001G024082P08LogH2 q11EdgeS001G024082P08LogH3_exact hBridge32
theorem q11EdgeS001G024082P08LogH1_exact : hsum (q11EdgeS001G024082P08LogY ^ 2) 1 5 = q11EdgeS001G024082P08LogH1 := by
  have hBridge1 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hInt2 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182619752477 : Int) * (-182619752477 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 916891875299 * 916891875299 := rfl
  have hBridge6 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08LogY ^ 2) = (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) := pow_two q11EdgeS001G024082P08LogY
  have hBridge8 : (q11EdgeS001G024082P08LogY ^ 2) = N3.frac (33349973994760747635529) (840690710989316966339401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P08LogH1 = N3.frac (591068742113274711814097648623552135094202556792099298757841832313318544472972922513407274508940227) (1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P08LogH2 = N3.frac (423796986790426860706665181064320541060542118852146446255342650807352911968) (2058789693105413835563026623990721452690222045352454946562516040605240266465) := rfl
  have hInt19 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2058789693105413835563026623990721452690222045352454946562516040605240266465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33349973994760747635529 : Int) * (423796986790426860706665181064320541060542118852146446255342650807352911968 : Int) * (1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465 : Int) = (14133618488518699888371476331895597060194443358537494488650882192519434715898372190859108886111072 : Int) * 840690710989316966339401 * 2058789693105413835563026623990721452690222045352454946562516040605240266465 := rfl
  have hBridge23 : ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH2) = N3.frac (14133618488518699888371476331895597060194443358537494488650882192519434715898372190859108886111072) (1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465 + (14133618488518699888371476331895597060194443358537494488650882192519434715898372190859108886111072 : Int) * 3) * (1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465 : Int) = (591068742113274711814097648623552135094202556792099298757841832313318544472972922513407274508940227 : Int) * 3 * 1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH2)) = N3.frac (591068742113274711814097648623552135094202556792099298757841832313318544472972922513407274508940227) (1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (591068742113274711814097648623552135094202556792099298757841832313318544472972922513407274508940227 : Int) * 1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465 = (591068742113274711814097648623552135094202556792099298757841832313318544472972922513407274508940227 : Int) * 1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH2)) = q11EdgeS001G024082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P08LogY ^ 2) 1 4 q11EdgeS001G024082P08LogH2 q11EdgeS001G024082P08LogH1 q11EdgeS001G024082P08LogH2_exact hBridge32
theorem q11EdgeS001G024082P08LogH0_exact : hsum (q11EdgeS001G024082P08LogY ^ 2) 0 6 = q11EdgeS001G024082P08LogH0 := by
  have hBridge1 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hInt2 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182619752477 : Int) * (-182619752477 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 916891875299 * 916891875299 := rfl
  have hBridge6 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08LogY ^ 2) = (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) := pow_two q11EdgeS001G024082P08LogY
  have hBridge8 : (q11EdgeS001G024082P08LogY ^ 2) = N3.frac (33349973994760747635529) (840690710989316966339401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P08LogH0 = N3.frac (1474784125003010492954270078602188151343485676813530723835103333881498701442621654360430740238147990954382700914754546633548) (1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P08LogH1 = N3.frac (591068742113274711814097648623552135094202556792099298757841832313318544472972922513407274508940227) (1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465) := rfl
  have hInt19 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33349973994760747635529 : Int) * (591068742113274711814097648623552135094202556792099298757841832313318544472972922513407274508940227 : Int) * (1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465 : Int) = (19712127178593658389175775147867817269693915957378793854995037491972689458690901392691511703450891206834521150261842525083 : Int) * 840690710989316966339401 * 1730805370874268035777178516874969614102024340300685412807572850362397329271223650967644496868487465 := rfl
  have hBridge23 : ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH1) = N3.frac (19712127178593658389175775147867817269693915957378793854995037491972689458690901392691511703450891206834521150261842525083) (1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465 + (19712127178593658389175775147867817269693915957378793854995037491972689458690901392691511703450891206834521150261842525083 : Int) * 1) * (1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465 : Int) = (1474784125003010492954270078602188151343485676813530723835103333881498701442621654360430740238147990954382700914754546633548 : Int) * 1 * 1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH1)) = N3.frac (1474784125003010492954270078602188151343485676813530723835103333881498701442621654360430740238147990954382700914754546633548) (1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1474784125003010492954270078602188151343485676813530723835103333881498701442621654360430740238147990954382700914754546633548 : Int) * 1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465 = (1474784125003010492954270078602188151343485676813530723835103333881498701442621654360430740238147990954382700914754546633548 : Int) * 1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P08LogY ^ 2) * q11EdgeS001G024082P08LogH1)) = q11EdgeS001G024082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P08LogY ^ 2) 0 5 q11EdgeS001G024082P08LogH1 q11EdgeS001G024082P08LogH0 q11EdgeS001G024082P08LogH1_exact hBridge32
theorem q11EdgeS001G024082P08LogP0_exact : (q11EdgeS001G024082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P08LogP0 := by
  have hBridge1 : q11EdgeS001G024082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082P08LogP1_exact : (q11EdgeS001G024082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P08LogP1 := by
  have hBridge1 : q11EdgeS001G024082P08LogP1 = N3.frac (33349973994760747635529) (840690710989316966339401) := rfl
  have hBridge2 : q11EdgeS001G024082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hInt4 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182619752477 : Int) * (-182619752477 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 916891875299 * 916891875299 := rfl
  have hBridge8 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P08LogY ^ 2) = (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) := pow_two q11EdgeS001G024082P08LogY
  have hBridge10 : (q11EdgeS001G024082P08LogY ^ 2) = N3.frac (33349973994760747635529) (840690710989316966339401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33349973994760747635529 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 1 * 840690710989316966339401 := rfl
  have hBridge15 : (q11EdgeS001G024082P08LogP0 * (q11EdgeS001G024082P08LogY ^ 2)) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33349973994760747635529 : Int) * 840690710989316966339401 = (33349973994760747635529 : Int) * 840690710989316966339401 := rfl
  have hBridge19 : (q11EdgeS001G024082P08LogP0 * (q11EdgeS001G024082P08LogY ^ 2)) = q11EdgeS001G024082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P08LogY ^ 2) 0 q11EdgeS001G024082P08LogP0 q11EdgeS001G024082P08LogP1 q11EdgeS001G024082P08LogP0_exact hBridge19
theorem q11EdgeS001G024082P08LogP2_exact : (q11EdgeS001G024082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P08LogP2 := by
  have hBridge1 : q11EdgeS001G024082P08LogP2 = N3.frac (1112220765451218139758357017830614964223109841) (706760871543723266672582315216415491269925038801) := rfl
  have hBridge2 : q11EdgeS001G024082P08LogP1 = N3.frac (33349973994760747635529) (840690710989316966339401) := rfl
  have hBridge3 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hInt4 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182619752477 : Int) * (-182619752477 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 916891875299 * 916891875299 := rfl
  have hBridge8 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P08LogY ^ 2) = (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) := pow_two q11EdgeS001G024082P08LogY
  have hBridge10 : (q11EdgeS001G024082P08LogY ^ 2) = N3.frac (33349973994760747635529) (840690710989316966339401) := hBridge9.trans hBridge8
  have hInt11 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (706760871543723266672582315216415491269925038801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33349973994760747635529 : Int) * (33349973994760747635529 : Int) * (706760871543723266672582315216415491269925038801 : Int) = (1112220765451218139758357017830614964223109841 : Int) * 840690710989316966339401 * 840690710989316966339401 := rfl
  have hBridge15 : (q11EdgeS001G024082P08LogP1 * (q11EdgeS001G024082P08LogY ^ 2)) = N3.frac (1112220765451218139758357017830614964223109841) (706760871543723266672582315216415491269925038801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (706760871543723266672582315216415491269925038801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (706760871543723266672582315216415491269925038801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1112220765451218139758357017830614964223109841 : Int) * 706760871543723266672582315216415491269925038801 = (1112220765451218139758357017830614964223109841 : Int) * 706760871543723266672582315216415491269925038801 := rfl
  have hBridge19 : (q11EdgeS001G024082P08LogP1 * (q11EdgeS001G024082P08LogY ^ 2)) = q11EdgeS001G024082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P08LogY ^ 2) 1 q11EdgeS001G024082P08LogP1 q11EdgeS001G024082P08LogP2 q11EdgeS001G024082P08LogP1_exact hBridge19
theorem q11EdgeS001G024082P08LogP3_exact : (q11EdgeS001G024082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P08LogP3 := by
  have hBridge1 : q11EdgeS001G024082P08LogP3 = N3.frac (37092533604231017954065532681432367322600417638216210693960001140889) (594167299597522030465519949203671414917813000101718599296541425860098201) := rfl
  have hBridge2 : q11EdgeS001G024082P08LogP2 = N3.frac (1112220765451218139758357017830614964223109841) (706760871543723266672582315216415491269925038801) := rfl
  have hBridge3 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hInt4 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182619752477 : Int) * (-182619752477 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 916891875299 * 916891875299 := rfl
  have hBridge8 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P08LogY ^ 2) = (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) := pow_two q11EdgeS001G024082P08LogY
  have hBridge10 : (q11EdgeS001G024082P08LogY ^ 2) = N3.frac (33349973994760747635529) (840690710989316966339401) := hBridge9.trans hBridge8
  have hInt11 : (706760871543723266672582315216415491269925038801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594167299597522030465519949203671414917813000101718599296541425860098201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1112220765451218139758357017830614964223109841 : Int) * (33349973994760747635529 : Int) * (594167299597522030465519949203671414917813000101718599296541425860098201 : Int) = (37092533604231017954065532681432367322600417638216210693960001140889 : Int) * 706760871543723266672582315216415491269925038801 * 840690710989316966339401 := rfl
  have hBridge15 : (q11EdgeS001G024082P08LogP2 * (q11EdgeS001G024082P08LogY ^ 2)) = N3.frac (37092533604231017954065532681432367322600417638216210693960001140889) (594167299597522030465519949203671414917813000101718599296541425860098201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594167299597522030465519949203671414917813000101718599296541425860098201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594167299597522030465519949203671414917813000101718599296541425860098201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37092533604231017954065532681432367322600417638216210693960001140889 : Int) * 594167299597522030465519949203671414917813000101718599296541425860098201 = (37092533604231017954065532681432367322600417638216210693960001140889 : Int) * 594167299597522030465519949203671414917813000101718599296541425860098201 := rfl
  have hBridge19 : (q11EdgeS001G024082P08LogP2 * (q11EdgeS001G024082P08LogY ^ 2)) = q11EdgeS001G024082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P08LogY ^ 2) 2 q11EdgeS001G024082P08LogP2 q11EdgeS001G024082P08LogP3 q11EdgeS001G024082P08LogP2_exact hBridge19
theorem q11EdgeS001G024082P08LogP4_exact : (q11EdgeS001G024082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P08LogP4 := by
  have hBridge1 : q11EdgeS001G024082P08LogP4 = N3.frac (1237035031100893594371431324676362637998694885329646799274731619759566635150299449151045281) (499510929545243300368594088564204794834639059249837059973325497940085809313484459153721355517601) := rfl
  have hBridge2 : q11EdgeS001G024082P08LogP3 = N3.frac (37092533604231017954065532681432367322600417638216210693960001140889) (594167299597522030465519949203671414917813000101718599296541425860098201) := rfl
  have hBridge3 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hInt4 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182619752477 : Int) * (-182619752477 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 916891875299 * 916891875299 := rfl
  have hBridge8 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P08LogY ^ 2) = (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) := pow_two q11EdgeS001G024082P08LogY
  have hBridge10 : (q11EdgeS001G024082P08LogY ^ 2) = N3.frac (33349973994760747635529) (840690710989316966339401) := hBridge9.trans hBridge8
  have hInt11 : (594167299597522030465519949203671414917813000101718599296541425860098201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (499510929545243300368594088564204794834639059249837059973325497940085809313484459153721355517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37092533604231017954065532681432367322600417638216210693960001140889 : Int) * (33349973994760747635529 : Int) * (499510929545243300368594088564204794834639059249837059973325497940085809313484459153721355517601 : Int) = (1237035031100893594371431324676362637998694885329646799274731619759566635150299449151045281 : Int) * 594167299597522030465519949203671414917813000101718599296541425860098201 * 840690710989316966339401 := rfl
  have hBridge15 : (q11EdgeS001G024082P08LogP3 * (q11EdgeS001G024082P08LogY ^ 2)) = N3.frac (1237035031100893594371431324676362637998694885329646799274731619759566635150299449151045281) (499510929545243300368594088564204794834639059249837059973325497940085809313484459153721355517601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (499510929545243300368594088564204794834639059249837059973325497940085809313484459153721355517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (499510929545243300368594088564204794834639059249837059973325497940085809313484459153721355517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1237035031100893594371431324676362637998694885329646799274731619759566635150299449151045281 : Int) * 499510929545243300368594088564204794834639059249837059973325497940085809313484459153721355517601 = (1237035031100893594371431324676362637998694885329646799274731619759566635150299449151045281 : Int) * 499510929545243300368594088564204794834639059249837059973325497940085809313484459153721355517601 := rfl
  have hBridge19 : (q11EdgeS001G024082P08LogP3 * (q11EdgeS001G024082P08LogY ^ 2)) = q11EdgeS001G024082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P08LogY ^ 2) 3 q11EdgeS001G024082P08LogP3 q11EdgeS001G024082P08LogP4 q11EdgeS001G024082P08LogP3_exact hBridge19
theorem q11EdgeS001G024082P08LogP5_exact : (q11EdgeS001G024082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P08LogP5 := by
  have hBridge1 : q11EdgeS001G024082P08LogP5 = N3.frac (41255086117822854037424967234270752847004657819698196975620072172583998766780715523668194424744391177899563388649) (419934198506325204780690996667913516327212629395714842707101961439978647037209452515942057297170880158022562702595297001) := rfl
  have hBridge2 : q11EdgeS001G024082P08LogP4 = N3.frac (1237035031100893594371431324676362637998694885329646799274731619759566635150299449151045281) (499510929545243300368594088564204794834639059249837059973325497940085809313484459153721355517601) := rfl
  have hBridge3 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hInt4 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182619752477 : Int) * (-182619752477 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 916891875299 * 916891875299 := rfl
  have hBridge8 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P08LogY ^ 2) = (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) := pow_two q11EdgeS001G024082P08LogY
  have hBridge10 : (q11EdgeS001G024082P08LogY ^ 2) = N3.frac (33349973994760747635529) (840690710989316966339401) := hBridge9.trans hBridge8
  have hInt11 : (499510929545243300368594088564204794834639059249837059973325497940085809313484459153721355517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (419934198506325204780690996667913516327212629395714842707101961439978647037209452515942057297170880158022562702595297001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1237035031100893594371431324676362637998694885329646799274731619759566635150299449151045281 : Int) * (33349973994760747635529 : Int) * (419934198506325204780690996667913516327212629395714842707101961439978647037209452515942057297170880158022562702595297001 : Int) = (41255086117822854037424967234270752847004657819698196975620072172583998766780715523668194424744391177899563388649 : Int) * 499510929545243300368594088564204794834639059249837059973325497940085809313484459153721355517601 * 840690710989316966339401 := rfl
  have hBridge15 : (q11EdgeS001G024082P08LogP4 * (q11EdgeS001G024082P08LogY ^ 2)) = N3.frac (41255086117822854037424967234270752847004657819698196975620072172583998766780715523668194424744391177899563388649) (419934198506325204780690996667913516327212629395714842707101961439978647037209452515942057297170880158022562702595297001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (419934198506325204780690996667913516327212629395714842707101961439978647037209452515942057297170880158022562702595297001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (419934198506325204780690996667913516327212629395714842707101961439978647037209452515942057297170880158022562702595297001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41255086117822854037424967234270752847004657819698196975620072172583998766780715523668194424744391177899563388649 : Int) * 419934198506325204780690996667913516327212629395714842707101961439978647037209452515942057297170880158022562702595297001 = (41255086117822854037424967234270752847004657819698196975620072172583998766780715523668194424744391177899563388649 : Int) * 419934198506325204780690996667913516327212629395714842707101961439978647037209452515942057297170880158022562702595297001 := rfl
  have hBridge19 : (q11EdgeS001G024082P08LogP4 * (q11EdgeS001G024082P08LogY ^ 2)) = q11EdgeS001G024082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P08LogY ^ 2) 4 q11EdgeS001G024082P08LogP4 q11EdgeS001G024082P08LogP5 q11EdgeS001G024082P08LogP4_exact hBridge19
theorem q11EdgeS001G024082P08LogP6_exact : (q11EdgeS001G024082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P08LogP6 := by
  have hBridge1 : q11EdgeS001G024082P08LogP6 = N3.frac (1375856049181007311264659568103481248101628572928761148592003982729666907416590540895014656796026599825678422474190404842662181627710321) (353034779911011503226419978589563041294508592210966359178595185223060623636632790060665751920688056381771406164665935267420916068721765363436401) := rfl
  have hBridge2 : q11EdgeS001G024082P08LogP5 = N3.frac (41255086117822854037424967234270752847004657819698196975620072172583998766780715523668194424744391177899563388649) (419934198506325204780690996667913516327212629395714842707101961439978647037209452515942057297170880158022562702595297001) := rfl
  have hBridge3 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hInt4 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182619752477 : Int) * (-182619752477 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 916891875299 * 916891875299 := rfl
  have hBridge8 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P08LogY ^ 2) = (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) := pow_two q11EdgeS001G024082P08LogY
  have hBridge10 : (q11EdgeS001G024082P08LogY ^ 2) = N3.frac (33349973994760747635529) (840690710989316966339401) := hBridge9.trans hBridge8
  have hInt11 : (419934198506325204780690996667913516327212629395714842707101961439978647037209452515942057297170880158022562702595297001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353034779911011503226419978589563041294508592210966359178595185223060623636632790060665751920688056381771406164665935267420916068721765363436401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41255086117822854037424967234270752847004657819698196975620072172583998766780715523668194424744391177899563388649 : Int) * (33349973994760747635529 : Int) * (353034779911011503226419978589563041294508592210966359178595185223060623636632790060665751920688056381771406164665935267420916068721765363436401 : Int) = (1375856049181007311264659568103481248101628572928761148592003982729666907416590540895014656796026599825678422474190404842662181627710321 : Int) * 419934198506325204780690996667913516327212629395714842707101961439978647037209452515942057297170880158022562702595297001 * 840690710989316966339401 := rfl
  have hBridge15 : (q11EdgeS001G024082P08LogP5 * (q11EdgeS001G024082P08LogY ^ 2)) = N3.frac (1375856049181007311264659568103481248101628572928761148592003982729666907416590540895014656796026599825678422474190404842662181627710321) (353034779911011503226419978589563041294508592210966359178595185223060623636632790060665751920688056381771406164665935267420916068721765363436401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353034779911011503226419978589563041294508592210966359178595185223060623636632790060665751920688056381771406164665935267420916068721765363436401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353034779911011503226419978589563041294508592210966359178595185223060623636632790060665751920688056381771406164665935267420916068721765363436401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1375856049181007311264659568103481248101628572928761148592003982729666907416590540895014656796026599825678422474190404842662181627710321 : Int) * 353034779911011503226419978589563041294508592210966359178595185223060623636632790060665751920688056381771406164665935267420916068721765363436401 = (1375856049181007311264659568103481248101628572928761148592003982729666907416590540895014656796026599825678422474190404842662181627710321 : Int) * 353034779911011503226419978589563041294508592210966359178595185223060623636632790060665751920688056381771406164665935267420916068721765363436401 := rfl
  have hBridge19 : (q11EdgeS001G024082P08LogP5 * (q11EdgeS001G024082P08LogY ^ 2)) = q11EdgeS001G024082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P08LogY ^ 2) 5 q11EdgeS001G024082P08LogP5 q11EdgeS001G024082P08LogP6 q11EdgeS001G024082P08LogP5_exact hBridge19
def q11EdgeS001G024082P08LogPositive : QI := ⟨((79551176191 : Rat) / 274877906944), ((159102354161 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082P08LogPositive_exact : logPos q11EdgeS001G024082P08LogArgument q11EdgeS001G024082P08LogK = q11EdgeS001G024082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082P08LogArgument q11EdgeS001G024082P08LogK q11EdgeS001G024082P08LogDown q11EdgeS001G024082P08LogUp q11EdgeS001G024082P08LogY q11EdgeS001G024082P08LogH0 q11EdgeS001G024082P08LogP6 q11EdgeS001G024082P08LogPositive
    q11EdgeS001G024082P08LogDown_exact q11EdgeS001G024082P08LogUp_exact q11EdgeS001G024082P08LogY_exact q11EdgeS001G024082P08LogH0_exact q11EdgeS001G024082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P08LogDown = N3.frac (367136061411) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G024082P08LogUp = N3.frac (734272122823) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082P08LogY = N3.frac (-182619752477) (916891875299) := rfl
  have hBridge7 : q11EdgeS001G024082P08LogH0 = N3.frac (1474784125003010492954270078602188151343485676813530723835103333881498701442621654360430740238147990954382700914754546633548) (1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465) := rfl
  have hBridge8 : q11EdgeS001G024082P08LogP6 = N3.frac (1375856049181007311264659568103481248101628572928761148592003982729666907416590540895014656796026599825678422474190404842662181627710321) (353034779911011503226419978589563041294508592210966359178595185223060623636632790060665751920688056381771406164665935267420916068721765363436401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367136061411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367136061410 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (916891875299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916891875298 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182619752477 : Int) * 1 < (0 : Int) * 916891875299 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182619752476 rfl
  have hBridge16 : q11EdgeS001G024082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G024082P08LogY) = N3.frac (182619752477) (916891875299) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182619752477) (916891875299))
  have hInt18 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1334143692780291999575454758981013944692387095859012484860319635643700616109687015541947530899585955676465910021619679643413995750306035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182619752477 : Int) * (1474784125003010492954270078602188151343485676813530723835103333881498701442621654360430740238147990954382700914754546633548 : Int) * (1334143692780291999575454758981013944692387095859012484860319635643700616109687015541947530899585955676465910021619679643413995750306035 : Int) = (-269324711865058803103142554234538934348929569306081798871201214997156780507248489337262109525392470140984203839383196783428889384298396 : Int) * 916891875299 * 1455071997824416834565094303454320334073791760856151929980108296389526011983930752967739228534697099747548179764492704108465 := rfl
  have hBridge22 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogH0) = N3.frac (-269324711865058803103142554234538934348929569306081798871201214997156780507248489337262109525392470140984203839383196783428889384298396) (1334143692780291999575454758981013944692387095859012484860319635643700616109687015541947530899585955676465910021619679643413995750306035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1334143692780291999575454758981013944692387095859012484860319635643700616109687015541947530899585955676465910021619679643413995750306035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1334143692780291999575454758981013944692387095859012484860319635643700616109687015541947530899585955676465910021619679643413995750306035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-269324711865058803103142554234538934348929569306081798871201214997156780507248489337262109525392470140984203839383196783428889384298396 : Int) * (1334143692780291999575454758981013944692387095859012484860319635643700616109687015541947530899585955676465910021619679643413995750306035 : Int) = (-538649423730117606206285108469077868697859138612163597742402429994313561014496978674524219050784940281968407678766393566857778768596792 : Int) * 1 * 1334143692780291999575454758981013944692387095859012484860319635643700616109687015541947530899585955676465910021619679643413995750306035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogH0)) = N3.frac (-538649423730117606206285108469077868697859138612163597742402429994313561014496978674524219050784940281968407678766393566857778768596792) (1334143692780291999575454758981013944692387095859012484860319635643700616109687015541947530899585955676465910021619679643413995750306035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (353034779911011503226419978589563041294508592210966359178595185223060623636632790060665751920688056381771406164665935267420916068721765363436401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (323694721398377069533233203171143885961503759662981409700264540639544308826556684032558389254983583130273829277856758579209304793426782201939065999809358899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182619752477 : Int) * (1375856049181007311264659568103481248101628572928761148592003982729666907416590540895014656796026599825678422474190404842662181627710321 : Int) * (323694721398377069533233203171143885961503759662981409700264540639544308826556684032558389254983583130273829277856758579209304793426782201939065999809358899 : Int) = (251258491145418693752679424164727469850330436128841103910125984387489953437075840101507122667377483537273324860836485653335389738581275785278215117 : Int) * 916891875299 * 353034779911011503226419978589563041294508592210966359178595185223060623636632790060665751920688056381771406164665935267420916068721765363436401 := rfl
  have hBridge32 : ((-q11EdgeS001G024082P08LogY) * q11EdgeS001G024082P08LogP6) = N3.frac (251258491145418693752679424164727469850330436128841103910125984387489953437075840101507122667377483537273324860836485653335389738581275785278215117) (323694721398377069533233203171143885961503759662981409700264540639544308826556684032558389254983583130273829277856758579209304793426782201939065999809358899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (916891875299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182619752477 : Int) * (-182619752477 : Int) * (840690710989316966339401 : Int) = (33349973994760747635529 : Int) * 916891875299 * 916891875299 := rfl
  have hBridge37 : (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) = N3.frac (33349973994760747635529) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G024082P08LogY ^ 2) = (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogY) := pow_two q11EdgeS001G024082P08LogY
  have hBridge39 : (q11EdgeS001G024082P08LogY ^ 2) = N3.frac (33349973994760747635529) (840690710989316966339401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 840690710989316966339401 - (33349973994760747635529 : Int) * 1) * (840690710989316966339401 : Int) = (807340736994556218703872 : Int) * 1 * 840690710989316966339401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G024082P08LogY ^ 2)) = N3.frac (807340736994556218703872) (840690710989316966339401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (323694721398377069533233203171143885961503759662981409700264540639544308826556684032558389254983583130273829277856758579209304793426782201939065999809358899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (840690710989316966339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (310853839014683906358253055702310530788354501102373339823486903298635982688077331809351339068778829218058702449817933895045844941130114255065887021337673728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (807340736994556218703872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (251258491145418693752679424164727469850330436128841103910125984387489953437075840101507122667377483537273324860836485653335389738581275785278215117 : Int) * 840690710989316966339401 * (310853839014683906358253055702310530788354501102373339823486903298635982688077331809351339068778829218058702449817933895045844941130114255065887021337673728 : Int) = (251258491145418693752679424164727469850330436128841103910125984387489953437075840101507122667377483537273324860836485653335389738581275785278215117 : Int) * 323694721398377069533233203171143885961503759662981409700264540639544308826556684032558389254983583130273829277856758579209304793426782201939065999809358899 * (807340736994556218703872 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G024082P08LogY) * q11EdgeS001G024082P08LogP6) / ((1 : Rat) - (q11EdgeS001G024082P08LogY ^ 2))) = N3.frac (251258491145418693752679424164727469850330436128841103910125984387489953437075840101507122667377483537273324860836485653335389738581275785278215117) (310853839014683906358253055702310530788354501102373339823486903298635982688077331809351339068778829218058702449817933895045844941130114255065887021337673728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (310853839014683906358253055702310530788354501102373339823486903298635982688077331809351339068778829218058702449817933895045844941130114255065887021337673728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (155426919507341953179126527851155265394177250551186669911743451649317991344038665904675669534389414609029351224908966947522922470565057127532943510668836864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (251258491145418693752679424164727469850330436128841103910125984387489953437075840101507122667377483537273324860836485653335389738581275785278215117 : Int) * (155426919507341953179126527851155265394177250551186669911743451649317991344038665904675669534389414609029351224908966947522922470565057127532943510668836864 : Int) = (251258491145418693752679424164727469850330436128841103910125984387489953437075840101507122667377483537273324860836485653335389738581275785278215117 : Int) * 1 * 310853839014683906358253055702310530788354501102373339823486903298635982688077331809351339068778829218058702449817933895045844941130114255065887021337673728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G024082P08LogY) * q11EdgeS001G024082P08LogP6) / ((1 : Rat) - (q11EdgeS001G024082P08LogY ^ 2)))) = N3.frac (251258491145418693752679424164727469850330436128841103910125984387489953437075840101507122667377483537273324860836485653335389738581275785278215117) (155426919507341953179126527851155265394177250551186669911743451649317991344038665904675669534389414609029351224908966947522922470565057127532943510668836864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G024082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G024082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G024082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G024082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734272122823 : Int) * 549755813888 - (367136061411 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G024082P08LogUp - q11EdgeS001G024082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734272122822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367136061411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (734272122822 : Int) = (1 : Int) * 1099511627776 * (367136061411 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G024082P08LogUp - q11EdgeS001G024082P08LogDown) / q11EdgeS001G024082P08LogDown) = N3.frac (1) (734272122822) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1334143692780291999575454758981013944692387095859012484860319635643700616109687015541947530899585955676465910021619679643413995750306035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (155426919507341953179126527851155265394177250551186669911743451649317991344038665904675669534389414609029351224908966947522922470565057127532943510668836864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-538649423730117606206285108469077868697859138612163597742402429994313561014496978674524219050784940281968407678766393566857778768596792 : Int) * 155426919507341953179126527851155265394177250551186669911743451649317991344038665904675669534389414609029351224908966947522922470565057127532943510668836864 - (251258491145418693752679424164727469850330436128841103910125984387489953437075840101507122667377483537273324860836485653335389738581275785278215117 : Int) * 1334143692780291999575454758981013944692387095859012484860319635643700616109687015541947530899585955676465910021619679643413995750306035) * (25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560 : Int) = (-10354133916123511696927080983496075100994249799101196359942349298051156496400590826320240296740185066000793189222188182441790481833348099941780815900963046177 : Int) * 1334143692780291999575454758981013944692387095859012484860319635643700616109687015541947530899585955676465910021619679643413995750306035 * 155426919507341953179126527851155265394177250551186669911743451649317991344038665904675669534389414609029351224908966947522922470565057127532943510668836864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P08LogY) * q11EdgeS001G024082P08LogP6) / ((1 : Rat) - (q11EdgeS001G024082P08LogY ^ 2))))) = N3.frac (-10354133916123511696927080983496075100994249799101196359942349298051156496400590826320240296740185066000793189222188182441790481833348099941780815900963046177) (25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G024082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2445739910002844073730075559181272391323017725081043294471518470968005044151914584567211673085618344353660865031240419992569180263827746013921325613056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10354133916123511696927080983496075100994249799101196359942349298051156496400590826320240296740185066000793189222188182441790481833348099941780815900963046177 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560) * (2445739910002844073730075559181272391323017725081043294471518470968005044151914584567211673085618344353660865031240419992569180263827746013921325613056000000000000000000000 : Int) = (707810564557619923094751224679328651164892808894078613662065768645552401594978177353537851556627542955627617909471684962969570929369434794245372022344271315588136390807727 : Int) * 25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P08LogY) * q11EdgeS001G024082P08LogP6) / ((1 : Rat) - (q11EdgeS001G024082P08LogY ^ 2))))) + ((q11EdgeS001G024082P08LogK : Rat) * L2.lo)) = N3.frac (707810564557619923094751224679328651164892808894078613662065768645552401594978177353537851556627542955627617909471684962969570929369434794245372022344271315588136390807727) (2445739910002844073730075559181272391323017725081043294471518470968005044151914584567211673085618344353660865031240419992569180263827746013921325613056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1334143692780291999575454758981013944692387095859012484860319635643700616109687015541947530899585955676465910021619679643413995750306035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (155426919507341953179126527851155265394177250551186669911743451649317991344038665904675669534389414609029351224908966947522922470565057127532943510668836864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-538649423730117606206285108469077868697859138612163597742402429994313561014496978674524219050784940281968407678766393566857778768596792 : Int) * 155426919507341953179126527851155265394177250551186669911743451649317991344038665904675669534389414609029351224908966947522922470565057127532943510668836864 + (251258491145418693752679424164727469850330436128841103910125984387489953437075840101507122667377483537273324860836485653335389738581275785278215117 : Int) * 1334143692780291999575454758981013944692387095859012484860319635643700616109687015541947530899585955676465910021619679643413995750306035) * (25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560 : Int) = (-10354133833208209618938912045111865126634184748492152437424785007709581648528906192085213063242834585766223621921990978365750216232669486209959806759152057567 : Int) * 1334143692780291999575454758981013944692387095859012484860319635643700616109687015541947530899585955676465910021619679643413995750306035 * 155426919507341953179126527851155265394177250551186669911743451649317991344038665904675669534389414609029351224908966947522922470565057127532943510668836864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P08LogY) * q11EdgeS001G024082P08LogP6) / ((1 : Rat) - (q11EdgeS001G024082P08LogY ^ 2))))) = N3.frac (-10354133833208209618938912045111865126634184748492152437424785007709581648528906192085213063242834585766223621921990978365750216232669486209959806759152057567) (25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734272122822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10354133833208209618938912045111865126634184748492152437424785007709581648528906192085213063242834585766223621921990978365750216232669486209959806759152057567 : Int) * 734272122822 + (1 : Int) * 25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560) * (25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560 : Int) = (-10354133833173283273621389604264584217991740453315779071439950718037470300943709513657137442789967487182685816880794320748063449439414110645548394021223333087 : Int) * 25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560 * 734272122822 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P08LogY) * q11EdgeS001G024082P08LogP6) / ((1 : Rat) - (q11EdgeS001G024082P08LogY ^ 2))))) + ((q11EdgeS001G024082P08LogUp - q11EdgeS001G024082P08LogDown) / q11EdgeS001G024082P08LogDown)) = N3.frac (-10354133833173283273621389604264584217991740453315779071439950718037470300943709513657137442789967487182685816880794320748063449439414110645548394021223333087) (25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G024082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2445739910002844073730075559181272391323017725081043294471518470968005044151914584567211673085618344353660865031240419992569180263827746013921325613056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10354133833173283273621389604264584217991740453315779071439950718037470300943709513657137442789967487182685816880794320748063449439414110645548394021223333087 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560) * (2445739910002844073730075559181272391323017725081043294471518470968005044151914584567211673085618344353660865031240419992569180263827746013921325613056000000000000000000000 : Int) = (707810572468370161831031362785694074870667614237788359764631326731435732511604056849658335195580175734975882395266526262428730336607819884365087149085961714380683204702033 : Int) * 25645441718711422274555877095440618790039246340945800535437669522137468571766379874271485473174253410489842952109979546341282207643234426042935679260358082560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P08LogY) * q11EdgeS001G024082P08LogP6) / ((1 : Rat) - (q11EdgeS001G024082P08LogY ^ 2))))) + ((q11EdgeS001G024082P08LogUp - q11EdgeS001G024082P08LogDown) / q11EdgeS001G024082P08LogDown)) + ((q11EdgeS001G024082P08LogK : Rat) * L2.hi)) = N3.frac (707810572468370161831031362785694074870667614237788359764631326731435732511604056849658335195580175734975882395266526262428730336607819884365087149085961714380683204702033) (2445739910002844073730075559181272391323017725081043294471518470968005044151914584567211673085618344353660865031240419992569180263827746013921325613056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2445739910002844073730075559181272391323017725081043294471518470968005044151914584567211673085618344353660865031240419992569180263827746013921325613056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318204704764 : Int) * 2445739910002844073730075559181272391323017725081043294471518470968005044151914584567211673085618344353660865031240419992569180263827746013921325613056000000000000000000000 ≤ (707810564557619923094751224679328651164892808894078613662065768645552401594978177353537851556627542955627617909471684962969570929369434794245372022344271315588136390807727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1811286104632112992249158022380640324732967384875917205093193495977749301630721848553735036658342347497873061377296135610472826970407379216443013872112845851305597208625152 rfl
  have hInt115 : (707810564557619923094751224679328651164892808894078613662065768645552401594978177353537851556627542955627617909471684962969570929369434794245372022344271315588136390807727 : Int) * 1099511627776 < ((318204704764 : Int)+1) * 2445739910002844073730075559181272391323017725081043294471518470968005044151914584567211673085618344353660865031240419992569180263827746013921325613056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634453805370731081480917536800632066590050340205126089378324974990255742521192736013476636427275996855787803653944284382096353293420366797478311740943154148694402791374847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P08LogY) * q11EdgeS001G024082P08LogP6) / ((1 : Rat) - (q11EdgeS001G024082P08LogY ^ 2))))) + ((q11EdgeS001G024082P08LogK : Rat) * L2.lo))) = N3.frac (318204704764) 1099511627776 := root129_rdn_cert (318204704764 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2445739910002844073730075559181272391323017725081043294471518470968005044151914584567211673085618344353660865031240419992569180263827746013921325613056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318204708322 : Int)-1) * 2445739910002844073730075559181272391323017725081043294471518470968005044151914584567211673085618344353660865031240419992569180263827746013921325613056000000000000000000000 < (707810572468370161831031362785694074870667614237788359764631326731435732511604056849658335195580175734975882395266526262428730336607819884365087149085961714380683204702033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276298146823726570838327260415138703510765371312447390665452245747994159657600185862999018095876802703033731607053650327238695842171241411453965690144578132916520886468607 rfl
  have hInt119 : (707810572468370161831031362785694074870667614237788359764631326731435732511604056849658335195580175734975882395266526262428730336607819884365087149085961714380683204702033 : Int) * 1099511627776 ≤ (318204708322 : Int) * 2445739910002844073730075559181272391323017725081043294471518470968005044151914584567211673085618344353660865031240419992569180263827746013921325613056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2169441763179117502891748298766133687812252353768595903806066225220010884494314398704212654989741541650627133424186769665330484421656504602467359922911421867083479113531392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P08LogY) * q11EdgeS001G024082P08LogP6) / ((1 : Rat) - (q11EdgeS001G024082P08LogY ^ 2))))) + ((q11EdgeS001G024082P08LogUp - q11EdgeS001G024082P08LogDown) / q11EdgeS001G024082P08LogDown)) + ((q11EdgeS001G024082P08LogK : Rat) * L2.hi))) = N3.frac (318204708322) 1099511627776 := root129_rup_cert (318204708322 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G024082P08LogPositive.lo = N3.frac (79551176191) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G024082P08LogPositive.hi = N3.frac (159102354161) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318204704764 : Int) * 274877906944 = (79551176191 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P08LogY) * q11EdgeS001G024082P08LogP6) / ((1 : Rat) - (q11EdgeS001G024082P08LogY ^ 2))))) + ((q11EdgeS001G024082P08LogK : Rat) * L2.lo))) = q11EdgeS001G024082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318204708322 : Int) * 549755813888 = (159102354161 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G024082P08LogY * q11EdgeS001G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P08LogY) * q11EdgeS001G024082P08LogP6) / ((1 : Rat) - (q11EdgeS001G024082P08LogY ^ 2))))) + ((q11EdgeS001G024082P08LogUp - q11EdgeS001G024082P08LogDown) / q11EdgeS001G024082P08LogDown)) + ((q11EdgeS001G024082P08LogK : Rat) * L2.hi))) = q11EdgeS001G024082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G024082P08LogValue : QI := ⟨((79551176191 : Rat) / 274877906944), ((159102354161 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082P08LogValue_exact : logI q11EdgeS001G024082P08LogArgument = q11EdgeS001G024082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082P08LogArgument q11EdgeS001G024082P08LogK q11EdgeS001G024082P08LogPositive q11EdgeS001G024082P08LogValue q11EdgeS001G024082P08LogK_exact q11EdgeS001G024082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P08LogArgument = N3.frac (2097171078491363178182263447122512874993041) (1570169910151305226732974699985476025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt7 : (0 : Int) * 1570169910151305226732974699985476025000000 < (2097171078491363178182263447122512874993041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097171078491363178182263447122512874993040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P08LogPositive.lo = N3.frac (79551176191) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G024082P08LogPositive.hi = N3.frac (159102354161) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G024082P08LogValue.lo = N3.frac (79551176191) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G024082P08LogValue.hi = N3.frac (159102354161) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79551176191 : Int) * 274877906944 = (79551176191 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G024082P08LogPositive.lo = q11EdgeS001G024082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159102354161 : Int) * 549755813888 = (159102354161 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G024082P08LogPositive.hi = q11EdgeS001G024082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082P08AtanMagnitude : Rat := ((1441209495522249454679 : Rat) / 141726033275000000000)
def q11EdgeS001G024082P08AtanReduced : Rat := ((141726033275000000000 : Rat) / 1441209495522249454679)
def q11EdgeS001G024082P08AtanRatio : Rat := ((141726033275000000000 : Rat) / 1441209495522249454679)
def q11EdgeS001G024082P08AtanDown : Rat := ((108124059707 : Rat) / 1099511627776)
def q11EdgeS001G024082P08AtanUp : Rat := ((27031014927 : Rat) / 274877906944)
def q11EdgeS001G024082P08AtanIndex : Nat := 0
theorem q11EdgeS001G024082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082P08AtanArgument = q11EdgeS001G024082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082P08AtanArgument = N3.frac (1441209495522249454679) (141726033275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (0 : Int) * 141726033275000000000 ≤ (1441209495522249454679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1441209495522249454679 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082P08AtanMagnitude = N3.frac (1441209495522249454679) (141726033275000000000) := rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1441209495522249454679 : Int) * 141726033275000000000 = (1441209495522249454679 : Int) * 141726033275000000000 := rfl
  have hBridge11 : q11EdgeS001G024082P08AtanArgument = q11EdgeS001G024082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082P08AtanMagnitude = q11EdgeS001G024082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G024082P08AtanMagnitude = N3.frac (1441209495522249454679) (141726033275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (1 : Int) * 141726033275000000000 < (1441209495522249454679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1299483462247249454678 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1441209495522249454679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1441209495522249454679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 141726033275000000000 * (1441209495522249454679 : Int) = (141726033275000000000 : Int) * 1 * (1441209495522249454679 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082P08AtanMagnitude) = N3.frac (141726033275000000000) (1441209495522249454679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082P08AtanReduced = N3.frac (141726033275000000000) (1441209495522249454679) := rfl
  have hInt14 : (1441209495522249454679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1441209495522249454679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141726033275000000000 : Int) * 1441209495522249454679 = (141726033275000000000 : Int) * 1441209495522249454679 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082P08AtanMagnitude) = q11EdgeS001G024082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082P08AtanIndex_exact : atIdx q11EdgeS001G024082P08AtanReduced = q11EdgeS001G024082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G024082P08AtanReduced = N3.frac (141726033275000000000) (1441209495522249454679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1441209495522249454679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1441209495522249454678 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (141726033275000000000 : Int) * 8 < (1 : Int) * 1441209495522249454679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307401229322249454678 rfl
  have hBridge13 : q11EdgeS001G024082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G024082P08AtanIndex]
theorem q11EdgeS001G024082P08AtanRatio_exact : (q11EdgeS001G024082P08AtanReduced - (q11EdgeS001G024082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082P08AtanReduced * ((q11EdgeS001G024082P08AtanIndex : Rat) / 4)) = q11EdgeS001G024082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G024082P08AtanReduced = N3.frac (141726033275000000000) (1441209495522249454679) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G024082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G024082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G024082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1441209495522249454679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1441209495522249454679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((141726033275000000000 : Int) * 1 - (0 : Int) * 1441209495522249454679) * (1441209495522249454679 : Int) = (141726033275000000000 : Int) * 1441209495522249454679 * 1 := rfl
  have hBridge16 : (q11EdgeS001G024082P08AtanReduced - ((q11EdgeS001G024082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (141726033275000000000) (1441209495522249454679) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1441209495522249454679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141726033275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1441209495522249454679 * 1 := rfl
  have hBridge22 : (q11EdgeS001G024082P08AtanReduced * ((q11EdgeS001G024082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082P08AtanReduced * ((q11EdgeS001G024082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1441209495522249454679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1441209495522249454679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (141726033275000000000 : Int) * 1 * (1441209495522249454679 : Int) = (141726033275000000000 : Int) * 1441209495522249454679 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P08AtanReduced - ((q11EdgeS001G024082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P08AtanReduced * ((q11EdgeS001G024082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (141726033275000000000) (1441209495522249454679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082P08AtanRatio = N3.frac (141726033275000000000) (1441209495522249454679) := rfl
  have hInt35 : (1441209495522249454679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1441209495522249454679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (141726033275000000000 : Int) * 1441209495522249454679 = (141726033275000000000 : Int) * 1441209495522249454679 := rfl
  have hBridge38 : ((q11EdgeS001G024082P08AtanReduced - ((q11EdgeS001G024082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P08AtanReduced * ((q11EdgeS001G024082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082P08AtanDown_exact : rdn q11EdgeS001G024082P08AtanRatio = q11EdgeS001G024082P08AtanDown := by
  have hBridge1 : q11EdgeS001G024082P08AtanRatio = N3.frac (141726033275000000000) (1441209495522249454679) := rfl
  have hInt2 : 0 < (1441209495522249454679 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (108124059707 : Int) * 1441209495522249454679 ≤ (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287741061739613480947 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 < ((108124059707 : Int)+1) * 1441209495522249454679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1153468433782635973731 rfl
  have hBridge5 : (rdn q11EdgeS001G024082P08AtanRatio) = N3.frac (108124059707) 1099511627776 := root129_rdn_cert (108124059707 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108124059707 : Int) * 1099511627776 = (108124059707 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082P08AtanRatio) = q11EdgeS001G024082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082P08AtanUp_exact : rup q11EdgeS001G024082P08AtanRatio = q11EdgeS001G024082P08AtanUp := by
  have hBridge1 : q11EdgeS001G024082P08AtanRatio = N3.frac (141726033275000000000) (1441209495522249454679) := rfl
  have hInt2 : 0 < (1441209495522249454679 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((108124059708 : Int)-1) * 1441209495522249454679 < (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287741061739613480946 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 ≤ (108124059708 : Int) * 1441209495522249454679 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1153468433782635973732 rfl
  have hBridge5 : (rup q11EdgeS001G024082P08AtanRatio) = N3.frac (108124059708) 1099511627776 := root129_rup_cert (108124059708 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P08AtanUp = N3.frac (27031014927) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108124059708 : Int) * 274877906944 = (27031014927 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082P08AtanRatio) = q11EdgeS001G024082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082P08AtanH0 : Rat := ((8918820034523851926792889343296133834216161010675187493024989956040112605373553300554147000161747617085257365969120932456733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G024082P08AtanH1 : Rat := ((2452848642338631327544832960035845386541425931050196497771028644320714066040246065303443953679060443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G024082P08AtanH2 : Rat := ((1216030486195758225873628638805414748388666801151468891648584251297229871213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G024082P08AtanH3 : Rat := ((143609006614899352117201589387346703748019040671439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G024082P08AtanH4 : Rat := ((13192966705173214813435295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G024082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P08AtanP1 : Rat := ((11690812287522900925849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G024082P08AtanP2 : Rat := ((136675091942096443506871755591579741396370801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G024082P08AtanP3 : Rat := ((1597842844274983326406157119011094759849519387023506170931409735049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G024082P08AtanP4 : Rat := ((18680080757380516181701821509914245235115139450087500300337513497848462748194893885381601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G024082P08AtanP5 : Rat := ((218385317650304236034410340529791759290999178108837114840869491678783707735870148146412887620691835049569904249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G024082P08AtanP6 : Rat := ((2553101755000768616710404610104463384356367080042128383508676083320793423116941680671897585584534390783174441936957599204048379032401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G024082P08AtanH6_exact : hsum (-q11EdgeS001G024082P08AtanDown ^ 2) 6 0 = q11EdgeS001G024082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108124059707 : Int) * (108124059707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11690812287522900925849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08AtanDown ^ 2) = (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) := pow_two q11EdgeS001G024082P08AtanDown
  have hBridge8 : (q11EdgeS001G024082P08AtanDown ^ 2) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P08AtanDown ^ 2)) = N3.frac (-11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082P08AtanH5_exact : hsum (-q11EdgeS001G024082P08AtanDown ^ 2) 5 1 = q11EdgeS001G024082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108124059707 : Int) * (108124059707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11690812287522900925849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08AtanDown ^ 2) = (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) := pow_two q11EdgeS001G024082P08AtanDown
  have hBridge8 : (q11EdgeS001G024082P08AtanDown ^ 2) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P08AtanDown ^ 2)) = N3.frac (-11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11690812287522900925849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH6)) = q11EdgeS001G024082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P08AtanDown ^ 2) 5 0 q11EdgeS001G024082P08AtanH6 q11EdgeS001G024082P08AtanH5 q11EdgeS001G024082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ebffb8c1ead9a3c6 : q11EdgeS001G024082P08AtanH4 = N3.frac (13192966705173214813435295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P08AtanH4_exact : hsum (-q11EdgeS001G024082P08AtanDown ^ 2) 4 2 = q11EdgeS001G024082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108124059707 : Int) * (108124059707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11690812287522900925849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08AtanDown ^ 2) = (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) := pow_two q11EdgeS001G024082P08AtanDown
  have hBridge8 : (q11EdgeS001G024082P08AtanDown ^ 2) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P08AtanDown ^ 2)) = N3.frac (-11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P08AtanH4 = N3.frac (13192966705173214813435295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ebffb8c1ead9a3c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11690812287522900925849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11690812287522900925849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH5) = N3.frac (-11690812287522900925849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11690812287522900925849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13192966705173214813435295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH5)) = N3.frac (13192966705173214813435295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13192966705173214813435295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13192966705173214813435295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH5)) = q11EdgeS001G024082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P08AtanDown ^ 2) 4 1 q11EdgeS001G024082P08AtanH5 q11EdgeS001G024082P08AtanH4 q11EdgeS001G024082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_acf63aa1ad2bd35a : q11EdgeS001G024082P08AtanH3 = N3.frac (143609006614899352117201589387346703748019040671439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P08AtanH3_exact : hsum (-q11EdgeS001G024082P08AtanDown ^ 2) 3 3 = q11EdgeS001G024082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108124059707 : Int) * (108124059707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11690812287522900925849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08AtanDown ^ 2) = (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) := pow_two q11EdgeS001G024082P08AtanDown
  have hBridge8 : (q11EdgeS001G024082P08AtanDown ^ 2) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P08AtanDown ^ 2)) = N3.frac (-11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P08AtanH3 = N3.frac (143609006614899352117201589387346703748019040671439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_acf63aa1ad2bd35a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P08AtanH4 = N3.frac (13192966705173214813435295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ebffb8c1ead9a3c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11690812287522900925849 : Int) * (13192966705173214813435295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-154236497265719540709029864509330742559754440455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH4) = N3.frac (-154236497265719540709029864509330742559754440455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-154236497265719540709029864509330742559754440455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143609006614899352117201589387346703748019040671439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH4)) = N3.frac (143609006614899352117201589387346703748019040671439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143609006614899352117201589387346703748019040671439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143609006614899352117201589387346703748019040671439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH4)) = q11EdgeS001G024082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P08AtanDown ^ 2) 3 2 q11EdgeS001G024082P08AtanH4 q11EdgeS001G024082P08AtanH3 q11EdgeS001G024082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ddd9e224e5f2803c : q11EdgeS001G024082P08AtanH2 = N3.frac (1216030486195758225873628638805414748388666801151468891648584251297229871213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P08AtanH2_exact : hsum (-q11EdgeS001G024082P08AtanDown ^ 2) 2 4 = q11EdgeS001G024082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108124059707 : Int) * (108124059707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11690812287522900925849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08AtanDown ^ 2) = (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) := pow_two q11EdgeS001G024082P08AtanDown
  have hBridge8 : (q11EdgeS001G024082P08AtanDown ^ 2) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P08AtanDown ^ 2)) = N3.frac (-11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P08AtanH2 = N3.frac (1216030486195758225873628638805414748388666801151468891648584251297229871213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddd9e224e5f2803c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P08AtanH3 = N3.frac (143609006614899352117201589387346703748019040671439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_acf63aa1ad2bd35a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11690812287522900925849 : Int) * (143609006614899352117201589387346703748019040671439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1678905939132422905519305841885556615955907876667009265937769239711126711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH3) = N3.frac (-1678905939132422905519305841885556615955907876667009265937769239711126711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1678905939132422905519305841885556615955907876667009265937769239711126711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216030486195758225873628638805414748388666801151468891648584251297229871213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH3)) = N3.frac (1216030486195758225873628638805414748388666801151468891648584251297229871213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216030486195758225873628638805414748388666801151468891648584251297229871213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216030486195758225873628638805414748388666801151468891648584251297229871213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH3)) = q11EdgeS001G024082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P08AtanDown ^ 2) 2 3 q11EdgeS001G024082P08AtanH3 q11EdgeS001G024082P08AtanH2 q11EdgeS001G024082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b31e88f9728e1eb0 : q11EdgeS001G024082P08AtanH1 = N3.frac (2452848642338631327544832960035845386541425931050196497771028644320714066040246065303443953679060443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P08AtanH1_exact : hsum (-q11EdgeS001G024082P08AtanDown ^ 2) 1 5 = q11EdgeS001G024082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108124059707 : Int) * (108124059707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11690812287522900925849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08AtanDown ^ 2) = (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) := pow_two q11EdgeS001G024082P08AtanDown
  have hBridge8 : (q11EdgeS001G024082P08AtanDown ^ 2) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P08AtanDown ^ 2)) = N3.frac (-11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P08AtanH1 = N3.frac (2452848642338631327544832960035845386541425931050196497771028644320714066040246065303443953679060443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b31e88f9728e1eb0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P08AtanH2 = N3.frac (1216030486195758225873628638805414748388666801151468891648584251297229871213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddd9e224e5f2803c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11690812287522900925849 : Int) * (1216030486195758225873628638805414748388666801151468891648584251297229871213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14216384150019817621417110589987305824697792271737451517804412713949717236393769973077256732684837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH2) = N3.frac (-14216384150019817621417110589987305824697792271737451517804412713949717236393769973077256732684837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14216384150019817621417110589987305824697792271737451517804412713949717236393769973077256732684837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452848642338631327544832960035845386541425931050196497771028644320714066040246065303443953679060443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH2)) = N3.frac (2452848642338631327544832960035845386541425931050196497771028644320714066040246065303443953679060443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452848642338631327544832960035845386541425931050196497771028644320714066040246065303443953679060443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452848642338631327544832960035845386541425931050196497771028644320714066040246065303443953679060443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH2)) = q11EdgeS001G024082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P08AtanDown ^ 2) 1 4 q11EdgeS001G024082P08AtanH2 q11EdgeS001G024082P08AtanH1 q11EdgeS001G024082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_daff86b8d9fe645a : q11EdgeS001G024082P08AtanH0 = N3.frac (8918820034523851926792889343296133834216161010675187493024989956040112605373553300554147000161747617085257365969120932456733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P08AtanH0_exact : hsum (-q11EdgeS001G024082P08AtanDown ^ 2) 0 6 = q11EdgeS001G024082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108124059707 : Int) * (108124059707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11690812287522900925849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P08AtanDown ^ 2) = (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) := pow_two q11EdgeS001G024082P08AtanDown
  have hBridge8 : (q11EdgeS001G024082P08AtanDown ^ 2) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P08AtanDown ^ 2)) = N3.frac (-11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P08AtanH0 = N3.frac (8918820034523851926792889343296133834216161010675187493024989956040112605373553300554147000161747617085257365969120932456733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_daff86b8d9fe645a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P08AtanH1 = N3.frac (2452848642338631327544832960035845386541425931050196497771028644320714066040246065303443953679060443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b31e88f9728e1eb0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11690812287522900925849 : Int) * (2452848642338631327544832960035845386541425931050196497771028644320714066040246065303443953679060443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-28675793047286336364870587694302310336269561478071978933244714373231404914801438837574148953929968840147124916449132091107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH1) = N3.frac (-28675793047286336364870587694302310336269561478071978933244714373231404914801438837574148953929968840147124916449132091107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-28675793047286336364870587694302310336269561478071978933244714373231404914801438837574148953929968840147124916449132091107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8918820034523851926792889343296133834216161010675187493024989956040112605373553300554147000161747617085257365969120932456733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH1)) = N3.frac (8918820034523851926792889343296133834216161010675187493024989956040112605373553300554147000161747617085257365969120932456733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8918820034523851926792889343296133834216161010675187493024989956040112605373553300554147000161747617085257365969120932456733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8918820034523851926792889343296133834216161010675187493024989956040112605373553300554147000161747617085257365969120932456733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P08AtanDown ^ 2)) * q11EdgeS001G024082P08AtanH1)) = q11EdgeS001G024082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P08AtanDown ^ 2) 0 5 q11EdgeS001G024082P08AtanH1 q11EdgeS001G024082P08AtanH0 q11EdgeS001G024082P08AtanH1_exact hBridge33
theorem q11EdgeS001G024082P08AtanP0_exact : (q11EdgeS001G024082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G024082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0e47ab39a3b7cb40 : q11EdgeS001G024082P08AtanP1 = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P08AtanP1_exact : (q11EdgeS001G024082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G024082P08AtanP1 = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e47ab39a3b7cb40
  have hBridge2 : q11EdgeS001G024082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108124059707 : Int) * (108124059707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11690812287522900925849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P08AtanDown ^ 2) = (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) := pow_two q11EdgeS001G024082P08AtanDown
  have hBridge10 : (q11EdgeS001G024082P08AtanDown ^ 2) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11690812287522900925849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11690812287522900925849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P08AtanP0 * (q11EdgeS001G024082P08AtanDown ^ 2)) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11690812287522900925849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11690812287522900925849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P08AtanP0 * (q11EdgeS001G024082P08AtanDown ^ 2)) = q11EdgeS001G024082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P08AtanDown ^ 2) 0 q11EdgeS001G024082P08AtanP0 q11EdgeS001G024082P08AtanP1 q11EdgeS001G024082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3ca4eb7b9f2a772e : q11EdgeS001G024082P08AtanP2 = N3.frac (136675091942096443506871755591579741396370801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P08AtanP2_exact : (q11EdgeS001G024082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G024082P08AtanP2 = N3.frac (136675091942096443506871755591579741396370801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3ca4eb7b9f2a772e
  have hBridge2 : q11EdgeS001G024082P08AtanP1 = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e47ab39a3b7cb40
  have hBridge3 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108124059707 : Int) * (108124059707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11690812287522900925849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P08AtanDown ^ 2) = (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) := pow_two q11EdgeS001G024082P08AtanDown
  have hBridge10 : (q11EdgeS001G024082P08AtanDown ^ 2) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11690812287522900925849 : Int) * (11690812287522900925849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (136675091942096443506871755591579741396370801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P08AtanP1 * (q11EdgeS001G024082P08AtanDown ^ 2)) = N3.frac (136675091942096443506871755591579741396370801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136675091942096443506871755591579741396370801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (136675091942096443506871755591579741396370801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P08AtanP1 * (q11EdgeS001G024082P08AtanDown ^ 2)) = q11EdgeS001G024082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P08AtanDown ^ 2) 1 q11EdgeS001G024082P08AtanP1 q11EdgeS001G024082P08AtanP2 q11EdgeS001G024082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c49d0cc41fc50e2 : q11EdgeS001G024082P08AtanP3 = N3.frac (1597842844274983326406157119011094759849519387023506170931409735049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P08AtanP3_exact : (q11EdgeS001G024082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G024082P08AtanP3 = N3.frac (1597842844274983326406157119011094759849519387023506170931409735049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c49d0cc41fc50e2
  have hBridge2 : q11EdgeS001G024082P08AtanP2 = N3.frac (136675091942096443506871755591579741396370801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3ca4eb7b9f2a772e
  have hBridge3 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108124059707 : Int) * (108124059707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11690812287522900925849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P08AtanDown ^ 2) = (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) := pow_two q11EdgeS001G024082P08AtanDown
  have hBridge10 : (q11EdgeS001G024082P08AtanDown ^ 2) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136675091942096443506871755591579741396370801 : Int) * (11690812287522900925849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1597842844274983326406157119011094759849519387023506170931409735049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P08AtanP2 * (q11EdgeS001G024082P08AtanDown ^ 2)) = N3.frac (1597842844274983326406157119011094759849519387023506170931409735049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1597842844274983326406157119011094759849519387023506170931409735049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1597842844274983326406157119011094759849519387023506170931409735049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P08AtanP2 * (q11EdgeS001G024082P08AtanDown ^ 2)) = q11EdgeS001G024082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P08AtanDown ^ 2) 2 q11EdgeS001G024082P08AtanP2 q11EdgeS001G024082P08AtanP3 q11EdgeS001G024082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1b4e94f43cd48872 : q11EdgeS001G024082P08AtanP4 = N3.frac (18680080757380516181701821509914245235115139450087500300337513497848462748194893885381601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P08AtanP4_exact : (q11EdgeS001G024082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G024082P08AtanP4 = N3.frac (18680080757380516181701821509914245235115139450087500300337513497848462748194893885381601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b4e94f43cd48872
  have hBridge2 : q11EdgeS001G024082P08AtanP3 = N3.frac (1597842844274983326406157119011094759849519387023506170931409735049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c49d0cc41fc50e2
  have hBridge3 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108124059707 : Int) * (108124059707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11690812287522900925849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P08AtanDown ^ 2) = (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) := pow_two q11EdgeS001G024082P08AtanDown
  have hBridge10 : (q11EdgeS001G024082P08AtanDown ^ 2) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1597842844274983326406157119011094759849519387023506170931409735049 : Int) * (11690812287522900925849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (18680080757380516181701821509914245235115139450087500300337513497848462748194893885381601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P08AtanP3 * (q11EdgeS001G024082P08AtanDown ^ 2)) = N3.frac (18680080757380516181701821509914245235115139450087500300337513497848462748194893885381601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18680080757380516181701821509914245235115139450087500300337513497848462748194893885381601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (18680080757380516181701821509914245235115139450087500300337513497848462748194893885381601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P08AtanP3 * (q11EdgeS001G024082P08AtanDown ^ 2)) = q11EdgeS001G024082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P08AtanDown ^ 2) 3 q11EdgeS001G024082P08AtanP3 q11EdgeS001G024082P08AtanP4 q11EdgeS001G024082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_89602b9aa36dae00 : q11EdgeS001G024082P08AtanP5 = N3.frac (218385317650304236034410340529791759290999178108837114840869491678783707735870148146412887620691835049569904249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P08AtanP5_exact : (q11EdgeS001G024082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G024082P08AtanP5 = N3.frac (218385317650304236034410340529791759290999178108837114840869491678783707735870148146412887620691835049569904249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89602b9aa36dae00
  have hBridge2 : q11EdgeS001G024082P08AtanP4 = N3.frac (18680080757380516181701821509914245235115139450087500300337513497848462748194893885381601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b4e94f43cd48872
  have hBridge3 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108124059707 : Int) * (108124059707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11690812287522900925849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P08AtanDown ^ 2) = (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) := pow_two q11EdgeS001G024082P08AtanDown
  have hBridge10 : (q11EdgeS001G024082P08AtanDown ^ 2) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18680080757380516181701821509914245235115139450087500300337513497848462748194893885381601 : Int) * (11690812287522900925849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (218385317650304236034410340529791759290999178108837114840869491678783707735870148146412887620691835049569904249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P08AtanP4 * (q11EdgeS001G024082P08AtanDown ^ 2)) = N3.frac (218385317650304236034410340529791759290999178108837114840869491678783707735870148146412887620691835049569904249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218385317650304236034410340529791759290999178108837114840869491678783707735870148146412887620691835049569904249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (218385317650304236034410340529791759290999178108837114840869491678783707735870148146412887620691835049569904249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P08AtanP4 * (q11EdgeS001G024082P08AtanDown ^ 2)) = q11EdgeS001G024082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P08AtanDown ^ 2) 4 q11EdgeS001G024082P08AtanP4 q11EdgeS001G024082P08AtanP5 q11EdgeS001G024082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_58e0249e9e2ad328 : q11EdgeS001G024082P08AtanP6 = N3.frac (2553101755000768616710404610104463384356367080042128383508676083320793423116941680671897585584534390783174441936957599204048379032401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P08AtanP6_exact : (q11EdgeS001G024082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G024082P08AtanP6 = N3.frac (2553101755000768616710404610104463384356367080042128383508676083320793423116941680671897585584534390783174441936957599204048379032401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_58e0249e9e2ad328
  have hBridge2 : q11EdgeS001G024082P08AtanP5 = N3.frac (218385317650304236034410340529791759290999178108837114840869491678783707735870148146412887620691835049569904249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89602b9aa36dae00
  have hBridge3 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108124059707 : Int) * (108124059707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11690812287522900925849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P08AtanDown ^ 2) = (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanDown) := pow_two q11EdgeS001G024082P08AtanDown
  have hBridge10 : (q11EdgeS001G024082P08AtanDown ^ 2) = N3.frac (11690812287522900925849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218385317650304236034410340529791759290999178108837114840869491678783707735870148146412887620691835049569904249 : Int) * (11690812287522900925849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2553101755000768616710404610104463384356367080042128383508676083320793423116941680671897585584534390783174441936957599204048379032401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P08AtanP5 * (q11EdgeS001G024082P08AtanDown ^ 2)) = N3.frac (2553101755000768616710404610104463384356367080042128383508676083320793423116941680671897585584534390783174441936957599204048379032401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2553101755000768616710404610104463384356367080042128383508676083320793423116941680671897585584534390783174441936957599204048379032401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2553101755000768616710404610104463384356367080042128383508676083320793423116941680671897585584534390783174441936957599204048379032401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P08AtanP5 * (q11EdgeS001G024082P08AtanDown ^ 2)) = q11EdgeS001G024082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P08AtanDown ^ 2) 5 q11EdgeS001G024082P08AtanP5 q11EdgeS001G024082P08AtanP6 q11EdgeS001G024082P08AtanP5_exact hBridge19
def q11EdgeS001G024082P08AtanSeries : QI := ⟨((15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773 : Rat) / (45045 * 2 ^ 520)), ((15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G024082P08AtanShifted : QI := ⟨((15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773 : Rat) / (45045 * 2 ^ 520)), ((15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G024082P08AtanPositive : QI := ⟨((4343204722301864598197279459629815094394128249441335912963308184417406316092531236059264532417305277213776382217338236384473227264392334117011238481794830358787258757220218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4343204722304583184216554255948533601411556658005837236374580605924023226959584619006629991635803783235205871573453744664541279348201794087395273760516412531615427488164530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G024082P08AtanValue : QI := ⟨((809665646415 : Rat) / 549755813888), ((50604102901 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_5843eb15448d7f2f : q11EdgeS001G024082P08AtanSeries.lo = N3.frac (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a60f81c165577ca : q11EdgeS001G024082P08AtanSeries.hi = N3.frac (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P08AtanSeries_exact : atser q11EdgeS001G024082P08AtanRatio = q11EdgeS001G024082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082P08AtanRatio q11EdgeS001G024082P08AtanDown q11EdgeS001G024082P08AtanUp q11EdgeS001G024082P08AtanH0 q11EdgeS001G024082P08AtanP6 q11EdgeS001G024082P08AtanSeries
    q11EdgeS001G024082P08AtanDown_exact q11EdgeS001G024082P08AtanUp_exact q11EdgeS001G024082P08AtanH0_exact q11EdgeS001G024082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P08AtanDown = N3.frac (108124059707) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G024082P08AtanUp = N3.frac (27031014927) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G024082P08AtanH0 = N3.frac (8918820034523851926792889343296133834216161010675187493024989956040112605373553300554147000161747617085257365969120932456733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_daff86b8d9fe645a
  have hBridge7 : q11EdgeS001G024082P08AtanP6 = N3.frac (2553101755000768616710404610104463384356367080042128383508676083320793423116941680671897585584534390783174441936957599204048379032401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_58e0249e9e2ad328
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (108124059707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108124059707 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (108124059707 : Int) * (8918820034523851926792889343296133834216161010675187493024989956040112605373553300554147000161747617085257365969120932456733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (964339029928844767048181360377595194873051032662569436879253660049956440630413406107863506431943738007191340747506781619255313086157231 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanH0) = N3.frac (964339029928844767048181360377595194873051032662569436879253660049956440630413406107863506431943738007191340747506781619255313086157231) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (108124059707 : Int) * (2553101755000768616710404610104463384356367080042128383508676083320793423116941680671897585584534390783174441936957599204048379032401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (276051726595749591744087585991063054477343123928084337413851486985500374915709116324205182420731338964834823850988008186265902610615892611566507 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanP6) = N3.frac (276051726595749591744087585991063054477343123928084337413851486985500374915709116324205182420731338964834823850988008186265902610615892611566507) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (276051726595749591744087585991063054477343123928084337413851486985500374915709116324205182420731338964834823850988008186265902610615892611566507 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (276051726595749591744087585991063054477343123928084337413851486985500374915709116324205182420731338964834823850988008186265902610615892611566507 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanP6) / (13 : Rat)) = N3.frac (276051726595749591744087585991063054477343123928084337413851486985500374915709116324205182420731338964834823850988008186265902610615892611566507) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((964339029928844767048181360377595194873051032662569436879253660049956440630413406107863506431943738007191340747506781619255313086157231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (276051726595749591744087585991063054477343123928084337413851486985500374915709116324205182420731338964834823850988008186265902610615892611566507 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanH0) - ((q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanP6) / (13 : Rat))) = N3.frac (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((964339029928844767048181360377595194873051032662569436879253660049956440630413406107863506431943738007191340747506781619255313086157231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (276051726595749591744087585991063054477343123928084337413851486985500374915709116324205182420731338964834823850988008186265902610615892611566507 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15155586577861322479018846316223646855545465082462480306730356645056899060265350661778111242594836688326802211137970731376371399371342155717560087136534793809283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanH0) + ((q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanP6) / (13 : Rat))) = N3.frac (15155586577861322479018846316223646855545465082462480306730356645056899060265350661778111242594836688326802211137970731376371399371342155717560087136534793809283) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27031014927 : Int) * 1099511627776 - (108124059707 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G024082P08AtanUp - q11EdgeS001G024082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15155586577861322479018846316223646855545465082462480306730356645056899060265350661778111242594836688326802211137970731376371399371342155717560087136534793809283 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanH0) + ((q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P08AtanUp - q11EdgeS001G024082P08AtanDown)) = N3.frac (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082P08AtanSeries.lo = N3.frac (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5843eb15448d7f2f
  have hBridge52 : q11EdgeS001G024082P08AtanSeries.hi = N3.frac (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a60f81c165577ca
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanH0) - ((q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanP6) / (13 : Rat))) = q11EdgeS001G024082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanH0) + ((q11EdgeS001G024082P08AtanDown * q11EdgeS001G024082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P08AtanUp - q11EdgeS001G024082P08AtanDown)) = q11EdgeS001G024082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_21a446cb2bffd662 : q11EdgeS001G024082P08AtanShifted.lo = N3.frac (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bbb26e8bbca30b6 : q11EdgeS001G024082P08AtanShifted.hi = N3.frac (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P08AtanShifted_exact : atanS q11EdgeS001G024082P08AtanReduced = q11EdgeS001G024082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082P08AtanReduced q11EdgeS001G024082P08AtanRatio q11EdgeS001G024082P08AtanIndex q11EdgeS001G024082P08AtanSeries q11EdgeS001G024082P08AtanShifted
    q11EdgeS001G024082P08AtanIndex_exact q11EdgeS001G024082P08AtanRatio_exact q11EdgeS001G024082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P08AtanSeries.lo = N3.frac (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5843eb15448d7f2f
  have hBridge5 : q11EdgeS001G024082P08AtanSeries.hi = N3.frac (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a60f81c165577ca
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G024082P08AtanSeries.lo) = N3.frac (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G024082P08AtanSeries.hi) = N3.frac (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G024082P08AtanShifted.lo = N3.frac (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21a446cb2bffd662
  have hBridge17 : q11EdgeS001G024082P08AtanShifted.hi = N3.frac (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bbb26e8bbca30b6
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G024082P08AtanSeries.lo) = q11EdgeS001G024082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G024082P08AtanSeries.hi) = q11EdgeS001G024082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G024082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7610323b8d685f74 : q11EdgeS001G024082P08AtanPositive.lo = N3.frac (4343204722301864598197279459629815094394128249441335912963308184417406316092531236059264532417305277213776382217338236384473227264392334117011238481794830358787258757220218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c1e37585266747f : q11EdgeS001G024082P08AtanPositive.hi = N3.frac (4343204722304583184216554255948533601411556658005837236374580605924023226959584619006629991635803783235205871573453744664541279348201794087395273760516412531615427488164530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P08AtanPositive_exact : atanP q11EdgeS001G024082P08AtanMagnitude = q11EdgeS001G024082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082P08AtanMagnitude q11EdgeS001G024082P08AtanReduced q11EdgeS001G024082P08AtanShifted q11EdgeS001G024082P08AtanPositive
    q11EdgeS001G024082P08AtanReduced_exact q11EdgeS001G024082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P08AtanMagnitude = N3.frac (1441209495522249454679) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (1 : Int) * 141726033275000000000 < (1441209495522249454679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1299483462247249454678 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082P08AtanShifted.lo = N3.frac (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21a446cb2bffd662
  have hBridge24 : q11EdgeS001G024082P08AtanShifted.hi = N3.frac (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bbb26e8bbca30b6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15155586578001941642467830186286230902761498258704925910066700270547349785511675531753247584953155876739297206978865135488735160699667609782033627948156634787203 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4343204722301864598197279459629815094394128249441335912963308184417406316092531236059264532417305277213776382217338236384473227264392334117011238481794830358787258757220218057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P08AtanShifted.hi) = N3.frac (4343204722301864598197279459629815094394128249441335912963308184417406316092531236059264532417305277213776382217338236384473227264392334117011238481794830358787258757220218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15155586577859409440553537771552860328574547015494952318881535020598621069460541144179945378418709946412626542958944426047084052474611333012468519000736637915773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4343204722304583184216554255948533601411556658005837236374580605924023226959584619006629991635803783235205871573453744664541279348201794087395273760516412531615427488164530999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P08AtanShifted.lo) = N3.frac (4343204722304583184216554255948533601411556658005837236374580605924023226959584619006629991635803783235205871573453744664541279348201794087395273760516412531615427488164530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082P08AtanPositive.lo = N3.frac (4343204722301864598197279459629815094394128249441335912963308184417406316092531236059264532417305277213776382217338236384473227264392334117011238481794830358787258757220218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7610323b8d685f74
  have hBridge46 : q11EdgeS001G024082P08AtanPositive.hi = N3.frac (4343204722304583184216554255948533601411556658005837236374580605924023226959584619006629991635803783235205871573453744664541279348201794087395273760516412531615427488164530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c1e37585266747f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4343204722301864598197279459629815094394128249441335912963308184417406316092531236059264532417305277213776382217338236384473227264392334117011238481794830358787258757220218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4343204722301864598197279459629815094394128249441335912963308184417406316092531236059264532417305277213776382217338236384473227264392334117011238481794830358787258757220218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P08AtanShifted.hi) = q11EdgeS001G024082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4343204722304583184216554255948533601411556658005837236374580605924023226959584619006629991635803783235205871573453744664541279348201794087395273760516412531615427488164530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4343204722304583184216554255948533601411556658005837236374580605924023226959584619006629991635803783235205871573453744664541279348201794087395273760516412531615427488164530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P08AtanShifted.lo) = q11EdgeS001G024082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082P08AtanValue_exact : atanI q11EdgeS001G024082P08AtanArgument = q11EdgeS001G024082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082P08AtanArgument q11EdgeS001G024082P08AtanMagnitude q11EdgeS001G024082P08AtanPositive q11EdgeS001G024082P08AtanValue
    q11EdgeS001G024082P08AtanMagnitude_exact q11EdgeS001G024082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P08AtanArgument = N3.frac (1441209495522249454679) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (0 : Int) * 141726033275000000000 ≤ (1441209495522249454679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1441209495522249454679 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P08AtanPositive.lo = N3.frac (4343204722301864598197279459629815094394128249441335912963308184417406316092531236059264532417305277213776382217338236384473227264392334117011238481794830358787258757220218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7610323b8d685f74
  have hBridge10 : q11EdgeS001G024082P08AtanPositive.hi = N3.frac (4343204722304583184216554255948533601411556658005837236374580605924023226959584619006629991635803783235205871573453744664541279348201794087395273760516412531615427488164530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c1e37585266747f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1619331292830 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4343204722301864598197279459629815094394128249441335912963308184417406316092531236059264532417305277213776382217338236384473227264392334117011238481794830358787258757220218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2178240221378083955238691817289223613327142771538555707398613623277741775036682640263227156351015572417380796920324337249147497062766063637437456867612309440112748749737951232 rfl
  have hInt13 : (4343204722301864598197279459629815094394128249441335912963308184417406316092531236059264532417305277213776382217338236384473227264392334117011238481794830358787258757220218057 : Int) * 1099511627776 < ((1619331292830 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 770757377275550255456190780582760462904830047741641361446883570240065162144288666231110869825391482759853016810194530723056329359422086964306213637656528959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G024082P08AtanPositive.lo) = N3.frac (1619331292830) 1099511627776 := root129_rdn_cert (1619331292830 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1619331292832 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4343204722304583184216554255948533601411556658005837236374580605924023226959584619006629991635803783235205871573453744664541279348201794087395273760516412531615427488164530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2218359562026357155988847368486427839395199545892715916670666452042503451000987929857926336420683897591175632485035511999831777705041294186270457510786229945878453218101428223 rfl
  have hInt17 : (4343204722304583184216554255948533601411556658005837236374580605924023226959584619006629991635803783235205871573453744664541279348201794087395273760516412531615427488164530999 : Int) * 1099511627776 ≤ (1619331292832 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 730638036627277054706035229385556236836773273387481152174830741475303486179983376636411689755723157586058181245483355972372048717146856415473212994482608454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G024082P08AtanPositive.hi) = N3.frac (1619331292832) 1099511627776 := root129_rup_cert (1619331292832 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082P08AtanValue.lo = N3.frac (809665646415) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G024082P08AtanValue.hi = N3.frac (50604102901) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1619331292830 : Int) * 549755813888 = (809665646415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082P08AtanPositive.lo) = q11EdgeS001G024082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1619331292832 : Int) * 34359738368 = (50604102901 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082P08AtanPositive.hi) = q11EdgeS001G024082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082P08 : EV := ⟨⟨((-449228925867 : Rat) / 549755813888), ((-898457849687 : Rat) / 1099511627776)⟩, ⟨((79551176191 : Rat) / 549755813888), ((159102354161 : Rat) / 1099511627776)⟩, ⟨((809665646415 : Rat) / 549755813888), ((50604102901 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS001G024082P08AtU_exact : edge q11EdgeS001G024082P08U q11EdgeS001G024082Y = q11EdgeS001G024082P08 := by
  refine q11Edge082_exact q11EdgeS001G024082P08U q11EdgeS001G024082Y q11EdgeS001G024082P08LogArgument q11EdgeS001G024082P08AtanArgument q11EdgeS001G024082P08LogValue q11EdgeS001G024082P08AtanValue q11EdgeS001G024082P08
    q11EdgeS001G024082P08LogArgument_exact q11EdgeS001G024082P08AtanArgument_exact q11EdgeS001G024082P08LogValue_exact q11EdgeS001G024082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P08U = N3.frac (1441209495522249454679) (1253064208311491605000) := rfl
  have hBridge5 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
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
  have hInt17 : 0 < (1253064208311491605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253064208311491604999 rfl
  have hInt18 : (0 : Int) * 1253064208311491605000 ≤ (1441209495522249454679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1441209495522249454679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082P08LogValue.lo = N3.frac (79551176191) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G024082P08LogValue.hi = N3.frac (159102354161) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79551176191 : Int) * (549755813888 : Int) = (79551176191 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P08LogValue.lo) = N3.frac (79551176191) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159102354161 : Int) * (1099511627776 : Int) = (159102354161 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P08LogValue.hi) = N3.frac (159102354161) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082P08AtanValue.lo = N3.frac (809665646415) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G024082P08AtanValue.hi = N3.frac (50604102901) (34359738368) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79551176191 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470204637697 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P08LogValue.lo) - (1 : Rat)) = N3.frac (-470204637697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1441209495522249454679 : Int) * (-470204637697 : Int) * (688879333694206441530054410240000 : Int) = (-677663388687515448639795016434263 : Int) * 1253064208311491605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P08LogValue.lo) - (1 : Rat))) = N3.frac (-677663388687515448639795016434263) (688879333694206441530054410240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (809665646415 : Int) * (2152747917794395129781420032 : Int) = (358595938579489607684765625 : Int) * 250612841662298321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082P08AtanValue.lo) = N3.frac (358595938579489607684765625) (2152747917794395129781420032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-677663388687515448639795016434263 : Int) * 2152747917794395129781420032 + (358595938579489607684765625 : Int) * 688879333694206441530054410240000) * (688879333694206441530054410240000 : Int) = (-562912688342078774180670016434263 : Int) * 688879333694206441530054410240000 * 2152747917794395129781420032 := rfl
  have hBridge57 : ((q11EdgeS001G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P08AtanValue.lo)) = N3.frac (-562912688342078774180670016434263) (688879333694206441530054410240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159102354161 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940409273615 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P08LogValue.hi) - (1 : Rat)) = N3.frac (-940409273615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (275551733477682576612021764096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1441209495522249454679 : Int) * (-940409273615 : Int) * (275551733477682576612021764096000 : Int) = (-271065354962223840949101650598917 : Int) * 1253064208311491605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P08LogValue.hi) - (1 : Rat))) = N3.frac (-271065354962223840949101650598917) (275551733477682576612021764096000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134546744862149695611338752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (50604102901 : Int) * (134546744862149695611338752 : Int) = (22412246161245781346171875 : Int) * 250612841662298321 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082P08AtanValue.hi) = N3.frac (22412246161245781346171875) (134546744862149695611338752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (275551733477682576612021764096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134546744862149695611338752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (275551733477682576612021764096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-271065354962223840949101650598917 : Int) * 134546744862149695611338752 + (22412246161245781346171875 : Int) * 275551733477682576612021764096000) * (275551733477682576612021764096000 : Int) = (-225165074823992480752141650598917 : Int) * 275551733477682576612021764096000 * 134546744862149695611338752 := rfl
  have hBridge77 : ((q11EdgeS001G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P08AtanValue.hi)) = N3.frac (-225165074823992480752141650598917) (275551733477682576612021764096000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688879333694206441530054410240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-898457851734 : Int) * 688879333694206441530054410240000 ≤ (-562912688342078774180670016434263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82829823990154936409548927270912 rfl
  have hInt80 : (-562912688342078774180670016434263 : Int) * 1099511627776 < ((-898457851734 : Int)+1) * 688879333694206441530054410240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606049509704051505120505482969087 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P08AtanValue.lo))) = N3.frac (-898457851734) 1099511627776 := root129_rdn_cert (-898457851734 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (275551733477682576612021764096000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-898457849687 : Int)-1) * 275551733477682576612021764096000 < (-225165074823992480752141650598917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126760709288779371805887229329407 rfl
  have hInt84 : (-225165074823992480752141650598917 : Int) * 1099511627776 ≤ (-898457849687 : Int) * 275551733477682576612021764096000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148791024188903204806134534766592 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P08AtanValue.hi))) = N3.frac (-898457849687) 1099511627776 := root129_rup_cert (-898457849687 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082P08.g.lo = N3.frac (-449228925867) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-898457851734 : Int) * 549755813888 = (-449228925867 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P08AtanValue.lo))) = q11EdgeS001G024082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082P08.g.hi = N3.frac (-898457849687) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-898457849687 : Int) * 1099511627776 = (-898457849687 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P08AtanValue.hi))) = q11EdgeS001G024082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082P08.l.lo = N3.frac (79551176191) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79551176191 : Int) * 549755813888 = (79551176191 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P08LogValue.lo) = q11EdgeS001G024082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082P08.l.hi = N3.frac (159102354161) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159102354161 : Int) * 1099511627776 = (159102354161 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P08LogValue.hi) = q11EdgeS001G024082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082P08.a.lo = N3.frac (809665646415) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (809665646415 : Int) * 549755813888 = (809665646415 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G024082P08AtanValue.lo = q11EdgeS001G024082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082P08.a.hi = N3.frac (50604102901) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (50604102901 : Int) * 34359738368 = (50604102901 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS001G024082P08AtanValue.hi = q11EdgeS001G024082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082P08_exact : edge (q11EdgeS001G024082X - pinnedEdge 8) q11EdgeS001G024082Y = q11EdgeS001G024082P08 := by
  rw [q11EdgeS001G024082P08U_exact]
  exact q11EdgeS001G024082P08AtU_exact

end Li2Lean.P0.Q11Data
end
