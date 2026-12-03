/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G016.Coordinates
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
def q11EdgeS001G016082P05U : Rat := ((59745013479714759853 : Rat) / 39135948127472922500)
def q11EdgeS001G016082P05LogArgument : Rat := ((3584512312460077767007867623821460581609 : Rat) / 1531622435836251348985405970691006250000)
def q11EdgeS001G016082P05AtanArgument : Rat := ((3144474393669197887 : Rat) / 204151353125000000)
theorem q11EdgeS001G016082P05U_exact : q11EdgeS001G016082X - pinnedEdge 5 = q11EdgeS001G016082P05U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187977936182507134081 : Int) * 32 - (28 : Int) * 78271896254945845000) * (39135948127472922500 : Int) = (59745013479714759853 : Int) * 78271896254945845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G016082X - pinnedEdge 5) = N3.frac (59745013479714759853) (39135948127472922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082P05U = N3.frac (59745013479714759853) (39135948127472922500) := rfl
  have hInt9 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (59745013479714759853 : Int) * 39135948127472922500 = (59745013479714759853 : Int) * 39135948127472922500 := rfl
  have hBridge12 : (q11EdgeS001G016082X - pinnedEdge 5) = q11EdgeS001G016082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G016082P05LogArgument_exact : q11EdgeS001G016082P05U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082P05LogArgument := by
  have hBridge1 : q11EdgeS001G016082P05U = N3.frac (59745013479714759853) (39135948127472922500) := rfl
  have hInt2 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59745013479714759853 : Int) * (59745013479714759853 : Int) * (1531622435836251348985405970691006250000 : Int) = (3569466635691298357544976998821460581609 : Int) * 39135948127472922500 * 39135948127472922500 := rfl
  have hBridge6 : (q11EdgeS001G016082P05U * q11EdgeS001G016082P05U) = N3.frac (3569466635691298357544976998821460581609) (1531622435836251348985405970691006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05U ^ 2) = (q11EdgeS001G016082P05U * q11EdgeS001G016082P05U) := pow_two q11EdgeS001G016082P05U
  have hBridge8 : (q11EdgeS001G016082P05U ^ 2) = N3.frac (3569466635691298357544976998821460581609) (1531622435836251348985405970691006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt10 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245059589733800215837664955310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1551550283750000 : Int) * (1551550283750000 : Int) * (245059589733800215837664955310561 : Int) = (2407308283004705514062500000000 : Int) * 15654379250989169 * 15654379250989169 := rfl
  have hBridge14 : (q11EdgeS001G016082Y * q11EdgeS001G016082Y) = N3.frac (2407308283004705514062500000000) (245059589733800215837664955310561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G016082Y ^ 2) = (q11EdgeS001G016082Y * q11EdgeS001G016082Y) := pow_two q11EdgeS001G016082Y
  have hBridge16 : (q11EdgeS001G016082Y ^ 2) = N3.frac (2407308283004705514062500000000) (245059589733800215837664955310561) := hBridge15.trans hBridge14
  have hInt17 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245059589733800215837664955310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3569466635691298357544976998821460581609 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 1531622435836251348985405970691006250000) * (1531622435836251348985405970691006250000 : Int) = (3584512312460077767007867623821460581609 : Int) * 1531622435836251348985405970691006250000 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082P05U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (3584512312460077767007867623821460581609) (1531622435836251348985405970691006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082P05LogArgument = N3.frac (3584512312460077767007867623821460581609) (1531622435836251348985405970691006250000) := rfl
  have hInt23 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3584512312460077767007867623821460581609 : Int) * 1531622435836251348985405970691006250000 = (3584512312460077767007867623821460581609 : Int) * 1531622435836251348985405970691006250000 := rfl
  have hBridge26 : ((q11EdgeS001G016082P05U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082P05AtanArgument_exact : q11EdgeS001G016082P05U / q11EdgeS001G016082Y = q11EdgeS001G016082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G016082P05U = N3.frac (59745013479714759853) (39135948127472922500) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (204151353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59745013479714759853 : Int) * 15654379250989169 * (204151353125000000 : Int) = (3144474393669197887 : Int) * 39135948127472922500 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082P05U / q11EdgeS001G016082Y) = N3.frac (3144474393669197887) (204151353125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082P05AtanArgument = N3.frac (3144474393669197887) (204151353125000000) := rfl
  have hInt10 : (204151353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (204151353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3144474393669197887 : Int) * 204151353125000000 = (3144474393669197887 : Int) * 204151353125000000 := rfl
  have hBridge13 : (q11EdgeS001G016082P05U / q11EdgeS001G016082Y) = q11EdgeS001G016082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082P05LogK : Int := 1
def q11EdgeS001G016082P05LogDown : Rat := ((321653437169 : Rat) / 274877906944)
def q11EdgeS001G016082P05LogUp : Rat := ((1286613748677 : Rat) / 1099511627776)
def q11EdgeS001G016082P05LogY : Rat := ((46775530225 : Rat) / 596531344113)
theorem q11EdgeS001G016082P05LogK_exact : logRed q11EdgeS001G016082P05LogArgument = q11EdgeS001G016082P05LogK := by
  have hBridge1 : q11EdgeS001G016082P05LogArgument = N3.frac (3584512312460077767007867623821460581609) (1531622435836251348985405970691006250000) := rfl
  have hInt2 : (1531622435836251348985405970691006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-200214883954359319186978136870411564711 : Int) * 3584512312460077767007867623821460581609 + (468570255880538948787717641287540513568 : Int) * 1531622435836251348985405970691006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082P05LogArgument.num = (3584512312460077767007867623821460581609 : Int) ∧ q11EdgeS001G016082P05LogArgument.den = (1531622435836251348985405970691006250000 : Nat) := N3.canonical hInt2 (-200214883954359319186978136870411564711) (468570255880538948787717641287540513568) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3584512312460077767007867623821460581609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3584512312460077767007867623821460581609 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3584512312460077767007867623821460581609 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1531622435836251348985405970691006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1531622435836251348985405970691006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1531622435836251348985405970691006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3063244871672502697970811941382012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3584512312460077767007867623821460581609 : Int) * 1 * (3063244871672502697970811941382012500000 : Int) = (3584512312460077767007867623821460581609 : Int) * 1531622435836251348985405970691006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G016082P05LogArgument / pow2z (1 : Int)) = N3.frac (3584512312460077767007867623821460581609) (3063244871672502697970811941382012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3063244871672502697970811941382012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3063244871672502697970811941382012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3584512312460077767007867623821460581609 : Int) * 3 ≤ (4 : Int) * 3063244871672502697970811941382012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1499442549309777490859644894063668255173 rfl
  have hBridge42 : (q11EdgeS001G016082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3063244871672502697970811941382012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3063244871672502697970811941382012499999 rfl
  have hInt45 : (2 : Int) * 3063244871672502697970811941382012500000 ≤ (3584512312460077767007867623821460581609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4627047194035227905081978988700356744827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G016082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G016082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3584512312460077767007867623821460581609 : Int) - (Nat.log2 1531622435836251348985405970691006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G016082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G016082P05LogDown_exact : rdn (q11EdgeS001G016082P05LogArgument / pow2z q11EdgeS001G016082P05LogK) = q11EdgeS001G016082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G016082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P05LogArgument = N3.frac (3584512312460077767007867623821460581609) (1531622435836251348985405970691006250000) := rfl
  have hInt10 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3063244871672502697970811941382012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3584512312460077767007867623821460581609 : Int) * 1 * (3063244871672502697970811941382012500000 : Int) = (3584512312460077767007867623821460581609 : Int) * 1531622435836251348985405970691006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P05LogArgument / pow2z q11EdgeS001G016082P05LogK) = N3.frac (3584512312460077767007867623821460581609) (3063244871672502697970811941382012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3063244871672502697970811941382012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1286613748676 : Int) * 3063244871672502697970811941382012500000 ≤ (3584512312460077767007867623821460581609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1002774591417629733727082904640829171584 rfl
  have hInt18 : (3584512312460077767007867623821460581609 : Int) * 1099511627776 < ((1286613748676 : Int)+1) * 3063244871672502697970811941382012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2060470280254872964243729036741183328415 rfl
  have hBridge19 : (rdn (q11EdgeS001G016082P05LogArgument / pow2z q11EdgeS001G016082P05LogK)) = N3.frac (1286613748676) 1099511627776 := root129_rdn_cert (1286613748676 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P05LogDown = N3.frac (321653437169) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286613748676 : Int) * 274877906944 = (321653437169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G016082P05LogArgument / pow2z q11EdgeS001G016082P05LogK)) = q11EdgeS001G016082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P05LogUp_exact : rup (q11EdgeS001G016082P05LogArgument / pow2z q11EdgeS001G016082P05LogK) = q11EdgeS001G016082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G016082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P05LogArgument = N3.frac (3584512312460077767007867623821460581609) (1531622435836251348985405970691006250000) := rfl
  have hInt10 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3063244871672502697970811941382012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3584512312460077767007867623821460581609 : Int) * 1 * (3063244871672502697970811941382012500000 : Int) = (3584512312460077767007867623821460581609 : Int) * 1531622435836251348985405970691006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P05LogArgument / pow2z q11EdgeS001G016082P05LogK) = N3.frac (3584512312460077767007867623821460581609) (3063244871672502697970811941382012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3063244871672502697970811941382012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1286613748677 : Int)-1) * 3063244871672502697970811941382012500000 < (3584512312460077767007867623821460581609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002774591417629733727082904640829171583 rfl
  have hInt18 : (3584512312460077767007867623821460581609 : Int) * 1099511627776 ≤ (1286613748677 : Int) * 3063244871672502697970811941382012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2060470280254872964243729036741183328416 rfl
  have hBridge19 : (rup (q11EdgeS001G016082P05LogArgument / pow2z q11EdgeS001G016082P05LogK)) = N3.frac (1286613748677) 1099511627776 := root129_rup_cert (1286613748677 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P05LogUp = N3.frac (1286613748677) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286613748677 : Int) * 1099511627776 = (1286613748677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G016082P05LogArgument / pow2z q11EdgeS001G016082P05LogK)) = q11EdgeS001G016082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P05LogY_exact : logCoordinate q11EdgeS001G016082P05LogDown = q11EdgeS001G016082P05LogY := by
  have hBridge1 : q11EdgeS001G016082P05LogDown = N3.frac (321653437169) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((321653437169 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (46775530225 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082P05LogDown - (1 : Rat)) = N3.frac (46775530225) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((321653437169 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (596531344113 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082P05LogDown + (1 : Rat)) = N3.frac (596531344113) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46775530225 : Int) * 274877906944 * (596531344113 : Int) = (46775530225 : Int) * 274877906944 * (596531344113 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082P05LogDown - (1 : Rat)) / (q11EdgeS001G016082P05LogDown + (1 : Rat))) = N3.frac (46775530225) (596531344113) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082P05LogDown = ((q11EdgeS001G016082P05LogDown - (1 : Rat)) / (q11EdgeS001G016082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082P05LogDown = N3.frac (46775530225) (596531344113) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hInt23 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46775530225 : Int) * 596531344113 = (46775530225 : Int) * 596531344113 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082P05LogDown = q11EdgeS001G016082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082P05LogH0 : Rat := ((440266739396977243450203883007687193740077898932866115025935140454552896096488116848510960981901373600138220191931582748 : Rat) / 439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373)
def q11EdgeS001G016082P05LogH1 : Rat := ((413087329251038915085617372984495502644704921624257515753144150058426946096237836486449172716239 : Rat) / 1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717)
def q11EdgeS001G016082P05LogH2 : Rat := ((3484998703035357074356518252554533411308657515175458149315046023618076768 : Rat) / 17348436405381925284757819185929569956449705185469271005420850486344274465)
def q11EdgeS001G016082P05LogH3 : Rat := ((1399613370013320860573285969818198247183994820471 : Rat) / 9750430651297369711015633884588352021986341590797)
def q11EdgeS001G016082P05LogH4 : Rat := ((437115293516928401586676 : Rat) / 3914346089601886617324459)
def q11EdgeS001G016082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P05LogP1 : Rat := ((2187950227829888550625 : Rat) / 355849644509262419756769)
def q11EdgeS001G016082P05LogP2 : Rat := ((4787126199460861215138054490208463187890625 : Rat) / 126628969497368437805397842656991584701121319361)
def q11EdgeS001G016082P05LogP3 : Rat := ((10473993858760819796606340928435172659427811389029092832275390625 : Rat) / 45060873780212792947422906976440441445323909572647457156937273990504609)
def q11EdgeS001G016082P05LogP4 : Rat := ((22916577249564589195393105163551570341762955906343562107438235721018022021636962890625 : Rat) / 16034895915965466232251665825940032004383679795642156626441411069175106781877620110509353448321)
def q11EdgeS001G016082P05LogP5 : Rat := ((50140330414266083660149097636515849426764743243843782837389328234922477927554340013174176445102691650390625 : Rat) / 5706012011439334969753282803896295424521253437609917643687000433050372712890068195622872646910985600351996848231434849)
def q11EdgeS001G016082P05LogP6 : Rat := ((109704547353359367917978095019476145951357491211583250865088462691814424576717212503191247328062047930487460260450839996337890625 : Rat) / 2030482345836268760690240855930601259363269013459386439044154631870262648633892965885207707599585279802531467771882948829340441881894450242881)
theorem q11EdgeS001G016082P05LogH6_exact : hsum (q11EdgeS001G016082P05LogY ^ 2) 6 0 = q11EdgeS001G016082P05LogH6 := by
  have hBridge1 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hInt2 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46775530225 : Int) * (46775530225 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 596531344113 * 596531344113 := rfl
  have hBridge6 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05LogY ^ 2) = (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) := pow_two q11EdgeS001G016082P05LogY
  have hBridge8 : (q11EdgeS001G016082P05LogY ^ 2) = N3.frac (2187950227829888550625) (355849644509262419756769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082P05LogH5_exact : hsum (q11EdgeS001G016082P05LogY ^ 2) 5 1 = q11EdgeS001G016082P05LogH5 := by
  have hBridge1 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hInt2 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46775530225 : Int) * (46775530225 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 596531344113 * 596531344113 := rfl
  have hBridge6 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05LogY ^ 2) = (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) := pow_two q11EdgeS001G016082P05LogY
  have hBridge8 : (q11EdgeS001G016082P05LogY ^ 2) = N3.frac (2187950227829888550625) (355849644509262419756769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2187950227829888550625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 355849644509262419756769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH6)) = q11EdgeS001G016082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P05LogY ^ 2) 5 0 q11EdgeS001G016082P05LogH6 q11EdgeS001G016082P05LogH5 q11EdgeS001G016082P05LogH6_exact hBridge32
theorem q11EdgeS001G016082P05LogH4_exact : hsum (q11EdgeS001G016082P05LogY ^ 2) 4 2 = q11EdgeS001G016082P05LogH4 := by
  have hBridge1 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hInt2 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46775530225 : Int) * (46775530225 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 596531344113 * 596531344113 := rfl
  have hBridge6 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05LogY ^ 2) = (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) := pow_two q11EdgeS001G016082P05LogY
  have hBridge8 : (q11EdgeS001G016082P05LogY ^ 2) = N3.frac (2187950227829888550625) (355849644509262419756769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P05LogH4 = N3.frac (437115293516928401586676) (3914346089601886617324459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3914346089601886617324459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2187950227829888550625 : Int) * (1 : Int) * (3914346089601886617324459 : Int) = (2187950227829888550625 : Int) * 355849644509262419756769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH5) = N3.frac (2187950227829888550625) (3914346089601886617324459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3914346089601886617324459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3914346089601886617324459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3914346089601886617324459 + (2187950227829888550625 : Int) * 9) * (3914346089601886617324459 : Int) = (437115293516928401586676 : Int) * 9 * 3914346089601886617324459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH5)) = N3.frac (437115293516928401586676) (3914346089601886617324459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3914346089601886617324459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3914346089601886617324459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (437115293516928401586676 : Int) * 3914346089601886617324459 = (437115293516928401586676 : Int) * 3914346089601886617324459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH5)) = q11EdgeS001G016082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P05LogY ^ 2) 4 1 q11EdgeS001G016082P05LogH5 q11EdgeS001G016082P05LogH4 q11EdgeS001G016082P05LogH5_exact hBridge32
theorem q11EdgeS001G016082P05LogH3_exact : hsum (q11EdgeS001G016082P05LogY ^ 2) 3 3 = q11EdgeS001G016082P05LogH3 := by
  have hBridge1 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hInt2 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46775530225 : Int) * (46775530225 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 596531344113 * 596531344113 := rfl
  have hBridge6 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05LogY ^ 2) = (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) := pow_two q11EdgeS001G016082P05LogY
  have hBridge8 : (q11EdgeS001G016082P05LogY ^ 2) = N3.frac (2187950227829888550625) (355849644509262419756769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P05LogH3 = N3.frac (1399613370013320860573285969818198247183994820471) (9750430651297369711015633884588352021986341590797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P05LogH4 = N3.frac (437115293516928401586676) (3914346089601886617324459) := rfl
  have hInt19 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3914346089601886617324459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1392918664471052815859376269226907431712334512971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2187950227829888550625 : Int) * (437115293516928401586676 : Int) * (1392918664471052815859376269226907431712334512971 : Int) = (956386506038292101987100084470116495951472500 : Int) * 355849644509262419756769 * 3914346089601886617324459 := rfl
  have hBridge23 : ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH4) = N3.frac (956386506038292101987100084470116495951472500) (1392918664471052815859376269226907431712334512971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1392918664471052815859376269226907431712334512971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9750430651297369711015633884588352021986341590797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1392918664471052815859376269226907431712334512971 + (956386506038292101987100084470116495951472500 : Int) * 7) * (9750430651297369711015633884588352021986341590797 : Int) = (1399613370013320860573285969818198247183994820471 : Int) * 7 * 1392918664471052815859376269226907431712334512971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH4)) = N3.frac (1399613370013320860573285969818198247183994820471) (9750430651297369711015633884588352021986341590797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9750430651297369711015633884588352021986341590797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9750430651297369711015633884588352021986341590797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1399613370013320860573285969818198247183994820471 : Int) * 9750430651297369711015633884588352021986341590797 = (1399613370013320860573285969818198247183994820471 : Int) * 9750430651297369711015633884588352021986341590797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH4)) = q11EdgeS001G016082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P05LogY ^ 2) 3 2 q11EdgeS001G016082P05LogH4 q11EdgeS001G016082P05LogH3 q11EdgeS001G016082P05LogH4_exact hBridge32
theorem q11EdgeS001G016082P05LogH2_exact : hsum (q11EdgeS001G016082P05LogY ^ 2) 2 4 = q11EdgeS001G016082P05LogH2 := by
  have hBridge1 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hInt2 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46775530225 : Int) * (46775530225 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 596531344113 * 596531344113 := rfl
  have hBridge6 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05LogY ^ 2) = (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) := pow_two q11EdgeS001G016082P05LogY
  have hBridge8 : (q11EdgeS001G016082P05LogY ^ 2) = N3.frac (2187950227829888550625) (355849644509262419756769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P05LogH2 = N3.frac (3484998703035357074356518252554533411308657515175458149315046023618076768) (17348436405381925284757819185929569956449705185469271005420850486344274465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P05LogH3 = N3.frac (1399613370013320860573285969818198247183994820471) (9750430651297369711015633884588352021986341590797) := rfl
  have hInt19 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9750430651297369711015633884588352021986341590797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3469687281076385056951563837185913991289941037093854201084170097268854893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2187950227829888550625 : Int) * (1399613370013320860573285969818198247183994820471 : Int) * (3469687281076385056951563837185913991289941037093854201084170097268854893 : Int) = (3062284391794403480990883073723884003743295616320789646175185269844375 : Int) * 355849644509262419756769 * 9750430651297369711015633884588352021986341590797 := rfl
  have hBridge23 : ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH3) = N3.frac (3062284391794403480990883073723884003743295616320789646175185269844375) (3469687281076385056951563837185913991289941037093854201084170097268854893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3469687281076385056951563837185913991289941037093854201084170097268854893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17348436405381925284757819185929569956449705185469271005420850486344274465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3469687281076385056951563837185913991289941037093854201084170097268854893 + (3062284391794403480990883073723884003743295616320789646175185269844375 : Int) * 5) * (17348436405381925284757819185929569956449705185469271005420850486344274465 : Int) = (3484998703035357074356518252554533411308657515175458149315046023618076768 : Int) * 5 * 3469687281076385056951563837185913991289941037093854201084170097268854893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH3)) = N3.frac (3484998703035357074356518252554533411308657515175458149315046023618076768) (17348436405381925284757819185929569956449705185469271005420850486344274465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17348436405381925284757819185929569956449705185469271005420850486344274465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17348436405381925284757819185929569956449705185469271005420850486344274465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3484998703035357074356518252554533411308657515175458149315046023618076768 : Int) * 17348436405381925284757819185929569956449705185469271005420850486344274465 = (3484998703035357074356518252554533411308657515175458149315046023618076768 : Int) * 17348436405381925284757819185929569956449705185469271005420850486344274465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH3)) = q11EdgeS001G016082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P05LogY ^ 2) 2 3 q11EdgeS001G016082P05LogH3 q11EdgeS001G016082P05LogH2 q11EdgeS001G016082P05LogH3_exact hBridge32
theorem q11EdgeS001G016082P05LogH1_exact : hsum (q11EdgeS001G016082P05LogY ^ 2) 1 5 = q11EdgeS001G016082P05LogH1 := by
  have hBridge1 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hInt2 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46775530225 : Int) * (46775530225 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 596531344113 * 596531344113 := rfl
  have hBridge6 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05LogY ^ 2) = (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) := pow_two q11EdgeS001G016082P05LogY
  have hBridge8 : (q11EdgeS001G016082P05LogY ^ 2) = N3.frac (2187950227829888550625) (355849644509262419756769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P05LogH1 = N3.frac (413087329251038915085617372984495502644704921624257515753144150058426946096237836486449172716239) (1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P05LogH2 = N3.frac (3484998703035357074356518252554533411308657515175458149315046023618076768) (17348436405381925284757819185929569956449705185469271005420850486344274465) := rfl
  have hInt19 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17348436405381925284757819185929569956449705185469271005420850486344274465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2187950227829888550625 : Int) * (3484998703035357074356518252554533411308657515175458149315046023618076768 : Int) * (1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717 : Int) = (1525000741258615124491283452034681198857140202775495674481265949599205361378920316709100876000 : Int) * 355849644509262419756769 * 17348436405381925284757819185929569956449705185469271005420850486344274465 := rfl
  have hBridge23 : ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH2) = N3.frac (1525000741258615124491283452034681198857140202775495674481265949599205361378920316709100876000) (1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717 + (1525000741258615124491283452034681198857140202775495674481265949599205361378920316709100876000 : Int) * 3) * (1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717 : Int) = (413087329251038915085617372984495502644704921624257515753144150058426946096237836486449172716239 : Int) * 3 * 1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH2)) = N3.frac (413087329251038915085617372984495502644704921624257515753144150058426946096237836486449172716239) (1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (413087329251038915085617372984495502644704921624257515753144150058426946096237836486449172716239 : Int) * 1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717 = (413087329251038915085617372984495502644704921624257515753144150058426946096237836486449172716239 : Int) * 1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH2)) = q11EdgeS001G016082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P05LogY ^ 2) 1 4 q11EdgeS001G016082P05LogH2 q11EdgeS001G016082P05LogH1 q11EdgeS001G016082P05LogH2_exact hBridge32
theorem q11EdgeS001G016082P05LogH0_exact : hsum (q11EdgeS001G016082P05LogY ^ 2) 0 6 = q11EdgeS001G016082P05LogH0 := by
  have hBridge1 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hInt2 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46775530225 : Int) * (46775530225 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 596531344113 * 596531344113 := rfl
  have hBridge6 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05LogY ^ 2) = (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) := pow_two q11EdgeS001G016082P05LogY
  have hBridge8 : (q11EdgeS001G016082P05LogY ^ 2) = N3.frac (2187950227829888550625) (355849644509262419756769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P05LogH0 = N3.frac (440266739396977243450203883007687193740077898932866115025935140454552896096488116848510960981901373600138220191931582748) (439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P05LogH1 = N3.frac (413087329251038915085617372984495502644704921624257515753144150058426946096237836486449172716239) (1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717) := rfl
  have hInt19 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2187950227829888550625 : Int) * (413087329251038915085617372984495502644704921624257515753144150058426946096237836486449172716239 : Int) * (439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373 : Int) = (903814516148450779201107107672446051941384236902456462036107109674197203952865785549767169755482373034462878111099375 : Int) * 355849644509262419756769 * 1234686985529340899883378268597382464337543344264446060235988652326483222204576748509220215520717 := rfl
  have hBridge23 : ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH1) = N3.frac (903814516148450779201107107672446051941384236902456462036107109674197203952865785549767169755482373034462878111099375) (439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373 + (903814516148450779201107107672446051941384236902456462036107109674197203952865785549767169755482373034462878111099375 : Int) * 1) * (439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373 : Int) = (440266739396977243450203883007687193740077898932866115025935140454552896096488116848510960981901373600138220191931582748 : Int) * 1 * 439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH1)) = N3.frac (440266739396977243450203883007687193740077898932866115025935140454552896096488116848510960981901373600138220191931582748) (439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (440266739396977243450203883007687193740077898932866115025935140454552896096488116848510960981901373600138220191931582748 : Int) * 439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373 = (440266739396977243450203883007687193740077898932866115025935140454552896096488116848510960981901373600138220191931582748 : Int) * 439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P05LogY ^ 2) * q11EdgeS001G016082P05LogH1)) = q11EdgeS001G016082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P05LogY ^ 2) 0 5 q11EdgeS001G016082P05LogH1 q11EdgeS001G016082P05LogH0 q11EdgeS001G016082P05LogH1_exact hBridge32
theorem q11EdgeS001G016082P05LogP0_exact : (q11EdgeS001G016082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P05LogP0 := by
  have hBridge1 : q11EdgeS001G016082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082P05LogP1_exact : (q11EdgeS001G016082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P05LogP1 := by
  have hBridge1 : q11EdgeS001G016082P05LogP1 = N3.frac (2187950227829888550625) (355849644509262419756769) := rfl
  have hBridge2 : q11EdgeS001G016082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hInt4 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46775530225 : Int) * (46775530225 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 596531344113 * 596531344113 := rfl
  have hBridge8 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P05LogY ^ 2) = (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) := pow_two q11EdgeS001G016082P05LogY
  have hBridge10 : (q11EdgeS001G016082P05LogY ^ 2) = N3.frac (2187950227829888550625) (355849644509262419756769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2187950227829888550625 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 1 * 355849644509262419756769 := rfl
  have hBridge15 : (q11EdgeS001G016082P05LogP0 * (q11EdgeS001G016082P05LogY ^ 2)) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2187950227829888550625 : Int) * 355849644509262419756769 = (2187950227829888550625 : Int) * 355849644509262419756769 := rfl
  have hBridge19 : (q11EdgeS001G016082P05LogP0 * (q11EdgeS001G016082P05LogY ^ 2)) = q11EdgeS001G016082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P05LogY ^ 2) 0 q11EdgeS001G016082P05LogP0 q11EdgeS001G016082P05LogP1 q11EdgeS001G016082P05LogP0_exact hBridge19
theorem q11EdgeS001G016082P05LogP2_exact : (q11EdgeS001G016082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P05LogP2 := by
  have hBridge1 : q11EdgeS001G016082P05LogP2 = N3.frac (4787126199460861215138054490208463187890625) (126628969497368437805397842656991584701121319361) := rfl
  have hBridge2 : q11EdgeS001G016082P05LogP1 = N3.frac (2187950227829888550625) (355849644509262419756769) := rfl
  have hBridge3 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hInt4 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46775530225 : Int) * (46775530225 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 596531344113 * 596531344113 := rfl
  have hBridge8 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P05LogY ^ 2) = (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) := pow_two q11EdgeS001G016082P05LogY
  have hBridge10 : (q11EdgeS001G016082P05LogY ^ 2) = N3.frac (2187950227829888550625) (355849644509262419756769) := hBridge9.trans hBridge8
  have hInt11 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126628969497368437805397842656991584701121319361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2187950227829888550625 : Int) * (2187950227829888550625 : Int) * (126628969497368437805397842656991584701121319361 : Int) = (4787126199460861215138054490208463187890625 : Int) * 355849644509262419756769 * 355849644509262419756769 := rfl
  have hBridge15 : (q11EdgeS001G016082P05LogP1 * (q11EdgeS001G016082P05LogY ^ 2)) = N3.frac (4787126199460861215138054490208463187890625) (126628969497368437805397842656991584701121319361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126628969497368437805397842656991584701121319361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126628969497368437805397842656991584701121319361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4787126199460861215138054490208463187890625 : Int) * 126628969497368437805397842656991584701121319361 = (4787126199460861215138054490208463187890625 : Int) * 126628969497368437805397842656991584701121319361 := rfl
  have hBridge19 : (q11EdgeS001G016082P05LogP1 * (q11EdgeS001G016082P05LogY ^ 2)) = q11EdgeS001G016082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P05LogY ^ 2) 1 q11EdgeS001G016082P05LogP1 q11EdgeS001G016082P05LogP2 q11EdgeS001G016082P05LogP1_exact hBridge19
theorem q11EdgeS001G016082P05LogP3_exact : (q11EdgeS001G016082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P05LogP3 := by
  have hBridge1 : q11EdgeS001G016082P05LogP3 = N3.frac (10473993858760819796606340928435172659427811389029092832275390625) (45060873780212792947422906976440441445323909572647457156937273990504609) := rfl
  have hBridge2 : q11EdgeS001G016082P05LogP2 = N3.frac (4787126199460861215138054490208463187890625) (126628969497368437805397842656991584701121319361) := rfl
  have hBridge3 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hInt4 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46775530225 : Int) * (46775530225 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 596531344113 * 596531344113 := rfl
  have hBridge8 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P05LogY ^ 2) = (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) := pow_two q11EdgeS001G016082P05LogY
  have hBridge10 : (q11EdgeS001G016082P05LogY ^ 2) = N3.frac (2187950227829888550625) (355849644509262419756769) := hBridge9.trans hBridge8
  have hInt11 : (126628969497368437805397842656991584701121319361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45060873780212792947422906976440441445323909572647457156937273990504609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4787126199460861215138054490208463187890625 : Int) * (2187950227829888550625 : Int) * (45060873780212792947422906976440441445323909572647457156937273990504609 : Int) = (10473993858760819796606340928435172659427811389029092832275390625 : Int) * 126628969497368437805397842656991584701121319361 * 355849644509262419756769 := rfl
  have hBridge15 : (q11EdgeS001G016082P05LogP2 * (q11EdgeS001G016082P05LogY ^ 2)) = N3.frac (10473993858760819796606340928435172659427811389029092832275390625) (45060873780212792947422906976440441445323909572647457156937273990504609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45060873780212792947422906976440441445323909572647457156937273990504609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45060873780212792947422906976440441445323909572647457156937273990504609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10473993858760819796606340928435172659427811389029092832275390625 : Int) * 45060873780212792947422906976440441445323909572647457156937273990504609 = (10473993858760819796606340928435172659427811389029092832275390625 : Int) * 45060873780212792947422906976440441445323909572647457156937273990504609 := rfl
  have hBridge19 : (q11EdgeS001G016082P05LogP2 * (q11EdgeS001G016082P05LogY ^ 2)) = q11EdgeS001G016082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P05LogY ^ 2) 2 q11EdgeS001G016082P05LogP2 q11EdgeS001G016082P05LogP3 q11EdgeS001G016082P05LogP2_exact hBridge19
theorem q11EdgeS001G016082P05LogP4_exact : (q11EdgeS001G016082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P05LogP4 := by
  have hBridge1 : q11EdgeS001G016082P05LogP4 = N3.frac (22916577249564589195393105163551570341762955906343562107438235721018022021636962890625) (16034895915965466232251665825940032004383679795642156626441411069175106781877620110509353448321) := rfl
  have hBridge2 : q11EdgeS001G016082P05LogP3 = N3.frac (10473993858760819796606340928435172659427811389029092832275390625) (45060873780212792947422906976440441445323909572647457156937273990504609) := rfl
  have hBridge3 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hInt4 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46775530225 : Int) * (46775530225 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 596531344113 * 596531344113 := rfl
  have hBridge8 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P05LogY ^ 2) = (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) := pow_two q11EdgeS001G016082P05LogY
  have hBridge10 : (q11EdgeS001G016082P05LogY ^ 2) = N3.frac (2187950227829888550625) (355849644509262419756769) := hBridge9.trans hBridge8
  have hInt11 : (45060873780212792947422906976440441445323909572647457156937273990504609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16034895915965466232251665825940032004383679795642156626441411069175106781877620110509353448321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10473993858760819796606340928435172659427811389029092832275390625 : Int) * (2187950227829888550625 : Int) * (16034895915965466232251665825940032004383679795642156626441411069175106781877620110509353448321 : Int) = (22916577249564589195393105163551570341762955906343562107438235721018022021636962890625 : Int) * 45060873780212792947422906976440441445323909572647457156937273990504609 * 355849644509262419756769 := rfl
  have hBridge15 : (q11EdgeS001G016082P05LogP3 * (q11EdgeS001G016082P05LogY ^ 2)) = N3.frac (22916577249564589195393105163551570341762955906343562107438235721018022021636962890625) (16034895915965466232251665825940032004383679795642156626441411069175106781877620110509353448321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16034895915965466232251665825940032004383679795642156626441411069175106781877620110509353448321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16034895915965466232251665825940032004383679795642156626441411069175106781877620110509353448321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22916577249564589195393105163551570341762955906343562107438235721018022021636962890625 : Int) * 16034895915965466232251665825940032004383679795642156626441411069175106781877620110509353448321 = (22916577249564589195393105163551570341762955906343562107438235721018022021636962890625 : Int) * 16034895915965466232251665825940032004383679795642156626441411069175106781877620110509353448321 := rfl
  have hBridge19 : (q11EdgeS001G016082P05LogP3 * (q11EdgeS001G016082P05LogY ^ 2)) = q11EdgeS001G016082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P05LogY ^ 2) 3 q11EdgeS001G016082P05LogP3 q11EdgeS001G016082P05LogP4 q11EdgeS001G016082P05LogP3_exact hBridge19
theorem q11EdgeS001G016082P05LogP5_exact : (q11EdgeS001G016082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P05LogP5 := by
  have hBridge1 : q11EdgeS001G016082P05LogP5 = N3.frac (50140330414266083660149097636515849426764743243843782837389328234922477927554340013174176445102691650390625) (5706012011439334969753282803896295424521253437609917643687000433050372712890068195622872646910985600351996848231434849) := rfl
  have hBridge2 : q11EdgeS001G016082P05LogP4 = N3.frac (22916577249564589195393105163551570341762955906343562107438235721018022021636962890625) (16034895915965466232251665825940032004383679795642156626441411069175106781877620110509353448321) := rfl
  have hBridge3 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hInt4 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46775530225 : Int) * (46775530225 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 596531344113 * 596531344113 := rfl
  have hBridge8 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P05LogY ^ 2) = (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) := pow_two q11EdgeS001G016082P05LogY
  have hBridge10 : (q11EdgeS001G016082P05LogY ^ 2) = N3.frac (2187950227829888550625) (355849644509262419756769) := hBridge9.trans hBridge8
  have hInt11 : (16034895915965466232251665825940032004383679795642156626441411069175106781877620110509353448321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5706012011439334969753282803896295424521253437609917643687000433050372712890068195622872646910985600351996848231434849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22916577249564589195393105163551570341762955906343562107438235721018022021636962890625 : Int) * (2187950227829888550625 : Int) * (5706012011439334969753282803896295424521253437609917643687000433050372712890068195622872646910985600351996848231434849 : Int) = (50140330414266083660149097636515849426764743243843782837389328234922477927554340013174176445102691650390625 : Int) * 16034895915965466232251665825940032004383679795642156626441411069175106781877620110509353448321 * 355849644509262419756769 := rfl
  have hBridge15 : (q11EdgeS001G016082P05LogP4 * (q11EdgeS001G016082P05LogY ^ 2)) = N3.frac (50140330414266083660149097636515849426764743243843782837389328234922477927554340013174176445102691650390625) (5706012011439334969753282803896295424521253437609917643687000433050372712890068195622872646910985600351996848231434849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5706012011439334969753282803896295424521253437609917643687000433050372712890068195622872646910985600351996848231434849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5706012011439334969753282803896295424521253437609917643687000433050372712890068195622872646910985600351996848231434849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50140330414266083660149097636515849426764743243843782837389328234922477927554340013174176445102691650390625 : Int) * 5706012011439334969753282803896295424521253437609917643687000433050372712890068195622872646910985600351996848231434849 = (50140330414266083660149097636515849426764743243843782837389328234922477927554340013174176445102691650390625 : Int) * 5706012011439334969753282803896295424521253437609917643687000433050372712890068195622872646910985600351996848231434849 := rfl
  have hBridge19 : (q11EdgeS001G016082P05LogP4 * (q11EdgeS001G016082P05LogY ^ 2)) = q11EdgeS001G016082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P05LogY ^ 2) 4 q11EdgeS001G016082P05LogP4 q11EdgeS001G016082P05LogP5 q11EdgeS001G016082P05LogP4_exact hBridge19
theorem q11EdgeS001G016082P05LogP6_exact : (q11EdgeS001G016082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P05LogP6 := by
  have hBridge1 : q11EdgeS001G016082P05LogP6 = N3.frac (109704547353359367917978095019476145951357491211583250865088462691814424576717212503191247328062047930487460260450839996337890625) (2030482345836268760690240855930601259363269013459386439044154631870262648633892965885207707599585279802531467771882948829340441881894450242881) := rfl
  have hBridge2 : q11EdgeS001G016082P05LogP5 = N3.frac (50140330414266083660149097636515849426764743243843782837389328234922477927554340013174176445102691650390625) (5706012011439334969753282803896295424521253437609917643687000433050372712890068195622872646910985600351996848231434849) := rfl
  have hBridge3 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hInt4 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46775530225 : Int) * (46775530225 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 596531344113 * 596531344113 := rfl
  have hBridge8 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P05LogY ^ 2) = (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) := pow_two q11EdgeS001G016082P05LogY
  have hBridge10 : (q11EdgeS001G016082P05LogY ^ 2) = N3.frac (2187950227829888550625) (355849644509262419756769) := hBridge9.trans hBridge8
  have hInt11 : (5706012011439334969753282803896295424521253437609917643687000433050372712890068195622872646910985600351996848231434849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2030482345836268760690240855930601259363269013459386439044154631870262648633892965885207707599585279802531467771882948829340441881894450242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50140330414266083660149097636515849426764743243843782837389328234922477927554340013174176445102691650390625 : Int) * (2187950227829888550625 : Int) * (2030482345836268760690240855930601259363269013459386439044154631870262648633892965885207707599585279802531467771882948829340441881894450242881 : Int) = (109704547353359367917978095019476145951357491211583250865088462691814424576717212503191247328062047930487460260450839996337890625 : Int) * 5706012011439334969753282803896295424521253437609917643687000433050372712890068195622872646910985600351996848231434849 * 355849644509262419756769 := rfl
  have hBridge15 : (q11EdgeS001G016082P05LogP5 * (q11EdgeS001G016082P05LogY ^ 2)) = N3.frac (109704547353359367917978095019476145951357491211583250865088462691814424576717212503191247328062047930487460260450839996337890625) (2030482345836268760690240855930601259363269013459386439044154631870262648633892965885207707599585279802531467771882948829340441881894450242881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2030482345836268760690240855930601259363269013459386439044154631870262648633892965885207707599585279802531467771882948829340441881894450242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2030482345836268760690240855930601259363269013459386439044154631870262648633892965885207707599585279802531467771882948829340441881894450242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109704547353359367917978095019476145951357491211583250865088462691814424576717212503191247328062047930487460260450839996337890625 : Int) * 2030482345836268760690240855930601259363269013459386439044154631870262648633892965885207707599585279802531467771882948829340441881894450242881 = (109704547353359367917978095019476145951357491211583250865088462691814424576717212503191247328062047930487460260450839996337890625 : Int) * 2030482345836268760690240855930601259363269013459386439044154631870262648633892965885207707599585279802531467771882948829340441881894450242881 := rfl
  have hBridge19 : (q11EdgeS001G016082P05LogP5 * (q11EdgeS001G016082P05LogY ^ 2)) = q11EdgeS001G016082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P05LogY ^ 2) 5 q11EdgeS001G016082P05LogP5 q11EdgeS001G016082P05LogP6 q11EdgeS001G016082P05LogP5_exact hBridge19
def q11EdgeS001G016082P05LogPositive : QI := ⟨((934909063707 : Rat) / 1099511627776), ((934909063709 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082P05LogPositive_exact : logPos q11EdgeS001G016082P05LogArgument q11EdgeS001G016082P05LogK = q11EdgeS001G016082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082P05LogArgument q11EdgeS001G016082P05LogK q11EdgeS001G016082P05LogDown q11EdgeS001G016082P05LogUp q11EdgeS001G016082P05LogY q11EdgeS001G016082P05LogH0 q11EdgeS001G016082P05LogP6 q11EdgeS001G016082P05LogPositive
    q11EdgeS001G016082P05LogDown_exact q11EdgeS001G016082P05LogUp_exact q11EdgeS001G016082P05LogY_exact q11EdgeS001G016082P05LogH0_exact q11EdgeS001G016082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P05LogDown = N3.frac (321653437169) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G016082P05LogUp = N3.frac (1286613748677) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G016082P05LogY = N3.frac (46775530225) (596531344113) := rfl
  have hBridge7 : q11EdgeS001G016082P05LogH0 = N3.frac (440266739396977243450203883007687193740077898932866115025935140454552896096488116848510960981901373600138220191931582748) (439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373) := rfl
  have hBridge8 : q11EdgeS001G016082P05LogP6 = N3.frac (109704547353359367917978095019476145951357491211583250865088462691814424576717212503191247328062047930487460260450839996337890625) (2030482345836268760690240855930601259363269013459386439044154631870262648633892965885207707599585279802531467771882948829340441881894450242881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (321653437169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321653437168 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (596531344113 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596531344112 rfl
  have hInt15 : (0 : Int) * 596531344113 ≤ (46775530225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46775530225 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G016082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (262093756132579850037464289307189920734926634455818378778923693659241896535306657858822152934718486918554499286525887297687057933149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46775530225 : Int) * (440266739396977243450203883007687193740077898932866115025935140454552896096488116848510960981901373600138220191931582748 : Int) * (262093756132579850037464289307189920734926634455818378778923693659241896535306657858822152934718486918554499286525887297687057933149 : Int) = (20593710175725507324642195012038436238134444555388774209273955821221559230222564426000856201652723378802282382765401049961162558300 : Int) * 596531344113 * 439362924880828792671002775900014747688136514695963658563899033344878698892535251062961193812145891227103757313820483373 := rfl
  have hBridge21 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogH0) = N3.frac (20593710175725507324642195012038436238134444555388774209273955821221559230222564426000856201652723378802282382765401049961162558300) (262093756132579850037464289307189920734926634455818378778923693659241896535306657858822152934718486918554499286525887297687057933149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (262093756132579850037464289307189920734926634455818378778923693659241896535306657858822152934718486918554499286525887297687057933149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (262093756132579850037464289307189920734926634455818378778923693659241896535306657858822152934718486918554499286525887297687057933149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (20593710175725507324642195012038436238134444555388774209273955821221559230222564426000856201652723378802282382765401049961162558300 : Int) * (262093756132579850037464289307189920734926634455818378778923693659241896535306657858822152934718486918554499286525887297687057933149 : Int) = (41187420351451014649284390024076872476268889110777548418547911642443118460445128852001712403305446757604564765530802099922325116600 : Int) * 1 * 262093756132579850037464289307189920734926634455818378778923693659241896535306657858822152934718486918554499286525887297687057933149 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogH0)) = N3.frac (41187420351451014649284390024076872476268889110777548418547911642443118460445128852001712403305446757604564765530802099922325116600) (262093756132579850037464289307189920734926634455818378778923693659241896535306657858822152934718486918554499286525887297687057933149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2030482345836268760690240855930601259363269013459386439044154631870262648633892965885207707599585279802531467771882948829340441881894450242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1211246362959426712839262115429989156696221391140531280419294305505382484823915614187279008678568091761973287689940076734072453647075855602181002239509553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46775530225 : Int) * (109704547353359367917978095019476145951357491211583250865088462691814424576717212503191247328062047930487460260450839996337890625 : Int) * (1211246362959426712839262115429989156696221391140531280419294305505382484823915614187279008678568091761973287689940076734072453647075855602181002239509553 : Int) = (5131488370547004869334279704471428428614233709947584220943702783939750476879218804720770098349216813647914896396204638375341892242431640625 : Int) * 596531344113 * 2030482345836268760690240855930601259363269013459386439044154631870262648633892965885207707599585279802531467771882948829340441881894450242881 := rfl
  have hBridge31 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogP6) = N3.frac (5131488370547004869334279704471428428614233709947584220943702783939750476879218804720770098349216813647914896396204638375341892242431640625) (1211246362959426712839262115429989156696221391140531280419294305505382484823915614187279008678568091761973287689940076734072453647075855602181002239509553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (596531344113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (46775530225 : Int) * (46775530225 : Int) * (355849644509262419756769 : Int) = (2187950227829888550625 : Int) * 596531344113 * 596531344113 := rfl
  have hBridge36 : (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) = N3.frac (2187950227829888550625) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G016082P05LogY ^ 2) = (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogY) := pow_two q11EdgeS001G016082P05LogY
  have hBridge38 : (q11EdgeS001G016082P05LogY ^ 2) = N3.frac (2187950227829888550625) (355849644509262419756769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 355849644509262419756769 - (2187950227829888550625 : Int) * 1) * (355849644509262419756769 : Int) = (353661694281432531206144 : Int) * 1 * 355849644509262419756769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G016082P05LogY ^ 2)) = N3.frac (353661694281432531206144) (355849644509262419756769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1211246362959426712839262115429989156696221391140531280419294305505382484823915614187279008678568091761973287689940076734072453647075855602181002239509553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (355849644509262419756769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1203798985122503734496537117412018624867553413667852439603653183709012419764166595021970137056535407190503372591536727786185201956415919033378607021948928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (353661694281432531206144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5131488370547004869334279704471428428614233709947584220943702783939750476879218804720770098349216813647914896396204638375341892242431640625 : Int) * 355849644509262419756769 * (1203798985122503734496537117412018624867553413667852439603653183709012419764166595021970137056535407190503372591536727786185201956415919033378607021948928 : Int) = (5131488370547004869334279704471428428614233709947584220943702783939750476879218804720770098349216813647914896396204638375341892242431640625 : Int) * 1211246362959426712839262115429989156696221391140531280419294305505382484823915614187279008678568091761973287689940076734072453647075855602181002239509553 * (353661694281432531206144 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogP6) / ((1 : Rat) - (q11EdgeS001G016082P05LogY ^ 2))) = N3.frac (5131488370547004869334279704471428428614233709947584220943702783939750476879218804720770098349216813647914896396204638375341892242431640625) (1203798985122503734496537117412018624867553413667852439603653183709012419764166595021970137056535407190503372591536727786185201956415919033378607021948928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1203798985122503734496537117412018624867553413667852439603653183709012419764166595021970137056535407190503372591536727786185201956415919033378607021948928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (601899492561251867248268558706009312433776706833926219801826591854506209882083297510985068528267703595251686295768363893092600978207959516689303510974464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5131488370547004869334279704471428428614233709947584220943702783939750476879218804720770098349216813647914896396204638375341892242431640625 : Int) * (601899492561251867248268558706009312433776706833926219801826591854506209882083297510985068528267703595251686295768363893092600978207959516689303510974464 : Int) = (5131488370547004869334279704471428428614233709947584220943702783939750476879218804720770098349216813647914896396204638375341892242431640625 : Int) * 1 * 1203798985122503734496537117412018624867553413667852439603653183709012419764166595021970137056535407190503372591536727786185201956415919033378607021948928 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogP6) / ((1 : Rat) - (q11EdgeS001G016082P05LogY ^ 2)))) = N3.frac (5131488370547004869334279704471428428614233709947584220943702783939750476879218804720770098349216813647914896396204638375341892242431640625) (601899492561251867248268558706009312433776706833926219801826591854506209882083297510985068528267703595251686295768363893092600978207959516689303510974464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G016082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G016082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G016082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G016082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1286613748677 : Int) * 274877906944 - (321653437169 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G016082P05LogUp - q11EdgeS001G016082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1286613748676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (321653437169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1286613748676 : Int) = (1 : Int) * 1099511627776 * (321653437169 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G016082P05LogUp - q11EdgeS001G016082P05LogDown) / q11EdgeS001G016082P05LogDown) = N3.frac (1) (1286613748676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (262093756132579850037464289307189920734926634455818378778923693659241896535306657858822152934718486918554499286525887297687057933149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (601899492561251867248268558706009312433776706833926219801826591854506209882083297510985068528267703595251686295768363893092600978207959516689303510974464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15448753642405464592705559673454239019133602142070772974913549190932326053640137969448616758892204392278126614924721339922710091774004294261692123448344576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((41187420351451014649284390024076872476268889110777548418547911642443118460445128852001712403305446757604564765530802099922325116600 : Int) * 601899492561251867248268558706009312433776706833926219801826591854506209882083297510985068528267703595251686295768363893092600978207959516689303510974464 - (5131488370547004869334279704471428428614233709947584220943702783939750476879218804720770098349216813647914896396204638375341892242431640625 : Int) * 262093756132579850037464289307189920734926634455818378778923693659241896535306657858822152934718486918554499286525887297687057933149) * (15448753642405464592705559673454239019133602142070772974913549190932326053640137969448616758892204392278126614924721339922710091774004294261692123448344576 : Int) = (2427735477429155152172662863519591869038987996520271422938630371652973883770874015291575285184642580198246271077738112743272057684671707800765094827289025 : Int) * 262093756132579850037464289307189920734926634455818378778923693659241896535306657858822152934718486918554499286525887297687057933149 * 601899492561251867248268558706009312433776706833926219801826591854506209882083297510985068528267703595251686295768363893092600978207959516689303510974464 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogP6) / ((1 : Rat) - (q11EdgeS001G016082P05LogY ^ 2))))) = N3.frac (2427735477429155152172662863519591869038987996520271422938630371652973883770874015291575285184642580198246271077738112743272057684671707800765094827289025) (15448753642405464592705559673454239019133602142070772974913549190932326053640137969448616758892204392278126614924721339922710091774004294261692123448344576) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G016082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15448753642405464592705559673454239019133602142070772974913549190932326053640137969448616758892204392278126614924721339922710091774004294261692123448344576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7366539784624798103668956600882644185606766768489252555329107852426684405155247673725422267385580249918998057806358976327281041991235873347135602688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2427735477429155152172662863519591869038987996520271422938630371652973883770874015291575285184642580198246271077738112743272057684671707800765094827289025 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15448753642405464592705559673454239019133602142070772974913549190932326053640137969448616758892204392278126614924721339922710091774004294261692123448344576) * (7366539784624798103668956600882644185606766768489252555329107852426684405155247673725422267385580249918998057806358976327281041991235873347135602688000000000000000000000 : Int) = (6263730768121570820617725260272155283320380074166119816600685455174124784104497769565042372219557658495898525466507279735396326351589545669427143674455097750172970116021 : Int) * 15448753642405464592705559673454239019133602142070772974913549190932326053640137969448616758892204392278126614924721339922710091774004294261692123448344576 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogP6) / ((1 : Rat) - (q11EdgeS001G016082P05LogY ^ 2))))) + ((q11EdgeS001G016082P05LogK : Rat) * L2.lo)) = N3.frac (6263730768121570820617725260272155283320380074166119816600685455174124784104497769565042372219557658495898525466507279735396326351589545669427143674455097750172970116021) (7366539784624798103668956600882644185606766768489252555329107852426684405155247673725422267385580249918998057806358976327281041991235873347135602688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (262093756132579850037464289307189920734926634455818378778923693659241896535306657858822152934718486918554499286525887297687057933149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (601899492561251867248268558706009312433776706833926219801826591854506209882083297510985068528267703595251686295768363893092600978207959516689303510974464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (46346260927216393778116679020362717057400806426212318924740647572796978160920413908345850276676613176834379844774164019768130275322012882785076370345033728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((41187420351451014649284390024076872476268889110777548418547911642443118460445128852001712403305446757604564765530802099922325116600 : Int) * 601899492561251867248268558706009312433776706833926219801826591854506209882083297510985068528267703595251686295768363893092600978207959516689303510974464 + (5131488370547004869334279704471428428614233709947584220943702783939750476879218804720770098349216813647914896396204638375341892242431640625 : Int) * 262093756132579850037464289307189920734926634455818378778923693659241896535306657858822152934718486918554499286525887297687057933149) * (46346260927216393778116679020362717057400806426212318924740647572796978160920413908345850276676613176834379844774164019768130275322012882785076370345033728 : Int) = (7283206432288255705727052829308653086191452589538820860807223042928946981541348767448165255249854739189884592622516117123861188568324926053700618954523325 : Int) * 262093756132579850037464289307189920734926634455818378778923693659241896535306657858822152934718486918554499286525887297687057933149 * 601899492561251867248268558706009312433776706833926219801826591854506209882083297510985068528267703595251686295768363893092600978207959516689303510974464 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogP6) / ((1 : Rat) - (q11EdgeS001G016082P05LogY ^ 2))))) = N3.frac (7283206432288255705727052829308653086191452589538820860807223042928946981541348767448165255249854739189884592622516117123861188568324926053700618954523325) (46346260927216393778116679020362717057400806426212318924740647572796978160920413908345850276676613176834379844774164019768130275322012882785076370345033728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (46346260927216393778116679020362717057400806426212318924740647572796978160920413908345850276676613176834379844774164019768130275322012882785076370345033728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1286613748676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (46346260927216393778116679020362717057400806426212318924740647572796978160920413908345850276676613176834379844774164019768130275322012882785076370345033728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7283206432288255705727052829308653086191452589538820860807223042928946981541348767448165255249854739189884592622516117123861188568324926053700618954523325 : Int) * 1286613748676 + (1 : Int) * 46346260927216393778116679020362717057400806426212318924740647572796978160920413908345850276676613176834379844774164019768130275322012882785076370345033728) * (46346260927216393778116679020362717057400806426212318924740647572796978160920413908345850276676613176834379844774164019768130275322012882785076370345033728 : Int) = (7283206432324277597281460185981276878106405012169775810565529817129625947248419695888874305004565220211802234999533569604798277189155253422191252851966653 : Int) * 46346260927216393778116679020362717057400806426212318924740647572796978160920413908345850276676613176834379844774164019768130275322012882785076370345033728 * 1286613748676 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogP6) / ((1 : Rat) - (q11EdgeS001G016082P05LogY ^ 2))))) + ((q11EdgeS001G016082P05LogUp - q11EdgeS001G016082P05LogDown) / q11EdgeS001G016082P05LogDown)) = N3.frac (7283206432324277597281460185981276878106405012169775810565529817129625947248419695888874305004565220211802234999533569604798277189155253422191252851966653) (46346260927216393778116679020362717057400806426212318924740647572796978160920413908345850276676613176834379844774164019768130275322012882785076370345033728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G016082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (46346260927216393778116679020362717057400806426212318924740647572796978160920413908345850276676613176834379844774164019768130275322012882785076370345033728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (22099619353874394311006869802647932556820300305467757665987323557280053215465743021176266802156740749756994173419076928981843125973707620041406808064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7283206432324277597281460185981276878106405012169775810565529817129625947248419695888874305004565220211802234999533569604798277189155253422191252851966653 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 46346260927216393778116679020362717057400806426212318924740647572796978160920413908345850276676613176834379844774164019768130275322012882785076370345033728) * (22099619353874394311006869802647932556820300305467757665987323557280053215465743021176266802156740749756994173419076928981843125973707620041406808064000000000000000000000 : Int) = (18791192304382265858464302612037911727402335568200208556975518045265624538690321644260191273959411259372416031589701589911820465937891221370151290072886544396256117937377 : Int) * 46346260927216393778116679020362717057400806426212318924740647572796978160920413908345850276676613176834379844774164019768130275322012882785076370345033728 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogP6) / ((1 : Rat) - (q11EdgeS001G016082P05LogY ^ 2))))) + ((q11EdgeS001G016082P05LogUp - q11EdgeS001G016082P05LogDown) / q11EdgeS001G016082P05LogDown)) + ((q11EdgeS001G016082P05LogK : Rat) * L2.hi)) = N3.frac (18791192304382265858464302612037911727402335568200208556975518045265624538690321644260191273959411259372416031589701589911820465937891221370151290072886544396256117937377) (22099619353874394311006869802647932556820300305467757665987323557280053215465743021176266802156740749756994173419076928981843125973707620041406808064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7366539784624798103668956600882644185606766768489252555329107852426684405155247673725422267385580249918998057806358976327281041991235873347135602688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (934909063707 : Int) * 7366539784624798103668956600882644185606766768489252555329107852426684405155247673725422267385580249918998057806358976327281041991235873347135602688000000000000000000000 ≤ (6263730768121570820617725260272155283320380074166119816600685455174124784104497769565042372219557658495898525466507279735396326351589545669427143674455097750172970116021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4027713440405865547380554979379712249576867985476816260016377800810066477096733580876488950830966740103076042346096782249063393255147839535113912697877757822853286199296 rfl
  have hInt114 : (6263730768121570820617725260272155283320380074166119816600685455174124784104497769565042372219557658495898525466507279735396326351589545669427143674455097750172970116021 : Int) * 1099511627776 < ((934909063707 : Int)+1) * 7366539784624798103668956600882644185606766768489252555329107852426684405155247673725422267385580249918998057806358976327281041991235873347135602688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3338826344218932556288401621502931936029898783012436295312730051616617928058514092848933316554613509815922015460262194078217648736088033812021689990122242177146713800703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogP6) / ((1 : Rat) - (q11EdgeS001G016082P05LogY ^ 2))))) + ((q11EdgeS001G016082P05LogK : Rat) * L2.lo))) = N3.frac (934909063707) 1099511627776 := root129_rdn_cert (934909063707 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (22099619353874394311006869802647932556820300305467757665987323557280053215465743021176266802156740749756994173419076928981843125973707620041406808064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((934909063709 : Int)-1) * 22099619353874394311006869802647932556820300305467757665987323557280053215465743021176266802156740749756994173419076928981843125973707620041406808064000000000000000000000 < (18791192304382265858464302612037911727402335568200208556975518045265624538690321644260191273959411259372416031589701589911820465937891221370151290072886544396256117937377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9283684648240986601015570161144496463745460652387820997322028017152049181088902073061664930985935891430439302001974170626652447259146849174729970783255393524016901783551 rfl
  have hInt118 : (18791192304382265858464302612037911727402335568200208556975518045265624538690321644260191273959411259372416031589701589911820465937891221370151290072886544396256117937377 : Int) * 1099511627776 ≤ (934909063709 : Int) * 22099619353874394311006869802647932556820300305467757665987323557280053215465743021176266802156740749756994173419076928981843125973707620041406808064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12815934705633407709991299641503436093074839653079936668665295540128004034376840948114601871170804858326554871417102758355190678714560770866676837280744606475983098216448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogP6) / ((1 : Rat) - (q11EdgeS001G016082P05LogY ^ 2))))) + ((q11EdgeS001G016082P05LogUp - q11EdgeS001G016082P05LogDown) / q11EdgeS001G016082P05LogDown)) + ((q11EdgeS001G016082P05LogK : Rat) * L2.hi))) = N3.frac (934909063709) 1099511627776 := root129_rup_cert (934909063709 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G016082P05LogPositive.lo = N3.frac (934909063707) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G016082P05LogPositive.hi = N3.frac (934909063709) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (934909063707 : Int) * 1099511627776 = (934909063707 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogP6) / ((1 : Rat) - (q11EdgeS001G016082P05LogY ^ 2))))) + ((q11EdgeS001G016082P05LogK : Rat) * L2.lo))) = q11EdgeS001G016082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (934909063709 : Int) * 1099511627776 = (934909063709 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P05LogY * q11EdgeS001G016082P05LogP6) / ((1 : Rat) - (q11EdgeS001G016082P05LogY ^ 2))))) + ((q11EdgeS001G016082P05LogUp - q11EdgeS001G016082P05LogDown) / q11EdgeS001G016082P05LogDown)) + ((q11EdgeS001G016082P05LogK : Rat) * L2.hi))) = q11EdgeS001G016082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G016082P05LogValue : QI := ⟨((934909063707 : Rat) / 1099511627776), ((934909063709 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082P05LogValue_exact : logI q11EdgeS001G016082P05LogArgument = q11EdgeS001G016082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082P05LogArgument q11EdgeS001G016082P05LogK q11EdgeS001G016082P05LogPositive q11EdgeS001G016082P05LogValue q11EdgeS001G016082P05LogK_exact q11EdgeS001G016082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P05LogArgument = N3.frac (3584512312460077767007867623821460581609) (1531622435836251348985405970691006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1531622435836251348985405970691006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1531622435836251348985405970691006249999 rfl
  have hInt7 : (0 : Int) * 1531622435836251348985405970691006250000 < (3584512312460077767007867623821460581609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3584512312460077767007867623821460581608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P05LogPositive.lo = N3.frac (934909063707) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G016082P05LogPositive.hi = N3.frac (934909063709) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G016082P05LogValue.lo = N3.frac (934909063707) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G016082P05LogValue.hi = N3.frac (934909063709) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (934909063707 : Int) * 1099511627776 = (934909063707 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G016082P05LogPositive.lo = q11EdgeS001G016082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (934909063709 : Int) * 1099511627776 = (934909063709 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G016082P05LogPositive.hi = q11EdgeS001G016082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082P05AtanMagnitude : Rat := ((3144474393669197887 : Rat) / 204151353125000000)
def q11EdgeS001G016082P05AtanReduced : Rat := ((204151353125000000 : Rat) / 3144474393669197887)
def q11EdgeS001G016082P05AtanRatio : Rat := ((204151353125000000 : Rat) / 3144474393669197887)
def q11EdgeS001G016082P05AtanDown : Rat := ((35692258623 : Rat) / 549755813888)
def q11EdgeS001G016082P05AtanUp : Rat := ((71384517247 : Rat) / 1099511627776)
def q11EdgeS001G016082P05AtanIndex : Nat := 0
theorem q11EdgeS001G016082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082P05AtanArgument = q11EdgeS001G016082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082P05AtanArgument = N3.frac (3144474393669197887) (204151353125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (204151353125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204151353124999999 rfl
  have hInt5 : (0 : Int) * 204151353125000000 ≤ (3144474393669197887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3144474393669197887 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082P05AtanMagnitude = N3.frac (3144474393669197887) (204151353125000000) := rfl
  have hInt8 : (204151353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (204151353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3144474393669197887 : Int) * 204151353125000000 = (3144474393669197887 : Int) * 204151353125000000 := rfl
  have hBridge11 : q11EdgeS001G016082P05AtanArgument = q11EdgeS001G016082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082P05AtanMagnitude = q11EdgeS001G016082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G016082P05AtanMagnitude = N3.frac (3144474393669197887) (204151353125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (204151353125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204151353124999999 rfl
  have hInt5 : (1 : Int) * 204151353125000000 < (3144474393669197887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2940323040544197886 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (204151353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3144474393669197887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3144474393669197887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 204151353125000000 * (3144474393669197887 : Int) = (204151353125000000 : Int) * 1 * (3144474393669197887 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082P05AtanMagnitude) = N3.frac (204151353125000000) (3144474393669197887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082P05AtanReduced = N3.frac (204151353125000000) (3144474393669197887) := rfl
  have hInt14 : (3144474393669197887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3144474393669197887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (204151353125000000 : Int) * 3144474393669197887 = (204151353125000000 : Int) * 3144474393669197887 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082P05AtanMagnitude) = q11EdgeS001G016082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082P05AtanIndex_exact : atIdx q11EdgeS001G016082P05AtanReduced = q11EdgeS001G016082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G016082P05AtanReduced = N3.frac (204151353125000000) (3144474393669197887) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3144474393669197887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3144474393669197886 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (204151353125000000 : Int) * 8 < (1 : Int) * 3144474393669197887 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1511263568669197886 rfl
  have hBridge13 : q11EdgeS001G016082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G016082P05AtanIndex]
theorem q11EdgeS001G016082P05AtanRatio_exact : (q11EdgeS001G016082P05AtanReduced - (q11EdgeS001G016082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082P05AtanReduced * ((q11EdgeS001G016082P05AtanIndex : Rat) / 4)) = q11EdgeS001G016082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G016082P05AtanReduced = N3.frac (204151353125000000) (3144474393669197887) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G016082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G016082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G016082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3144474393669197887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3144474393669197887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((204151353125000000 : Int) * 1 - (0 : Int) * 3144474393669197887) * (3144474393669197887 : Int) = (204151353125000000 : Int) * 3144474393669197887 * 1 := rfl
  have hBridge16 : (q11EdgeS001G016082P05AtanReduced - ((q11EdgeS001G016082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (204151353125000000) (3144474393669197887) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3144474393669197887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204151353125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3144474393669197887 * 1 := rfl
  have hBridge22 : (q11EdgeS001G016082P05AtanReduced * ((q11EdgeS001G016082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082P05AtanReduced * ((q11EdgeS001G016082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3144474393669197887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3144474393669197887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (204151353125000000 : Int) * 1 * (3144474393669197887 : Int) = (204151353125000000 : Int) * 3144474393669197887 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P05AtanReduced - ((q11EdgeS001G016082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P05AtanReduced * ((q11EdgeS001G016082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (204151353125000000) (3144474393669197887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082P05AtanRatio = N3.frac (204151353125000000) (3144474393669197887) := rfl
  have hInt35 : (3144474393669197887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3144474393669197887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (204151353125000000 : Int) * 3144474393669197887 = (204151353125000000 : Int) * 3144474393669197887 := rfl
  have hBridge38 : ((q11EdgeS001G016082P05AtanReduced - ((q11EdgeS001G016082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P05AtanReduced * ((q11EdgeS001G016082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082P05AtanDown_exact : rdn q11EdgeS001G016082P05AtanRatio = q11EdgeS001G016082P05AtanDown := by
  have hBridge1 : q11EdgeS001G016082P05AtanRatio = N3.frac (204151353125000000) (3144474393669197887) := rfl
  have hInt2 : 0 < (3144474393669197887 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71384517246 : Int) * 3144474393669197887 ≤ (204151353125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2657484616461740798 rfl
  have hInt4 : (204151353125000000 : Int) * 1099511627776 < ((71384517246 : Int)+1) * 3144474393669197887 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486989777207457088 rfl
  have hBridge5 : (rdn q11EdgeS001G016082P05AtanRatio) = N3.frac (71384517246) 1099511627776 := root129_rdn_cert (71384517246 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71384517246 : Int) * 549755813888 = (35692258623 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082P05AtanRatio) = q11EdgeS001G016082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082P05AtanUp_exact : rup q11EdgeS001G016082P05AtanRatio = q11EdgeS001G016082P05AtanUp := by
  have hBridge1 : q11EdgeS001G016082P05AtanRatio = N3.frac (204151353125000000) (3144474393669197887) := rfl
  have hInt2 : 0 < (3144474393669197887 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71384517247 : Int)-1) * 3144474393669197887 < (204151353125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2657484616461740797 rfl
  have hInt4 : (204151353125000000 : Int) * 1099511627776 ≤ (71384517247 : Int) * 3144474393669197887 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486989777207457089 rfl
  have hBridge5 : (rup q11EdgeS001G016082P05AtanRatio) = N3.frac (71384517247) 1099511627776 := root129_rup_cert (71384517247 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P05AtanUp = N3.frac (71384517247) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71384517247 : Int) * 1099511627776 = (71384517247 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082P05AtanRatio) = q11EdgeS001G016082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082P05AtanH0 : Rat := ((138500681756876161680478690555355786677690469477656706659939014025380556791769465694560777818627238619152475509249455739 : Rat) / (55 * 2 ^ 390))
def q11EdgeS001G016082P05AtanH1 : Rat := ((457746351860346403643386464438005329480292405565496918831316609523472590854289773498983913277967 : Rat) / (165 * 2 ^ 312))
def q11EdgeS001G016082P05AtanH2 : Rat := ((302765519418716465180925828624664675164975992538247452152569032415391099 : Rat) / (55 * 2 ^ 234))
def q11EdgeS001G016082P05AtanH3 : Rat := ((1001499642444061161549235815725942498809525538055 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G016082P05AtanH4 : Rat := ((3313080568009730169736823 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G016082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P05AtanP1 : Rat := ((1273937325611117856129 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G016082P05AtanP2 : Rat := ((1622916309585207319166891263929705142864641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G016082P05AtanP3 : Rat := ((2067493663123644007540391035477747597310104107291870069559234689 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G016082P05AtanP4 : Rat := ((2633857347917668486186699856528783551117902712868849579899860401732128532115648058881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G016082P05AtanP5 : Rat := ((3355369185847426167338543093482723169370603829181837496844206342471038167972504345458690199761837078731649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G016082P05AtanP6 : Rat := ((4274530047056423973130653205385150945142950391149226569678206828851883436805198064888808337304161517176047941843990519380926721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G016082P05AtanH6_exact : hsum (-q11EdgeS001G016082P05AtanDown ^ 2) 6 0 = q11EdgeS001G016082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35692258623 : Int) * (35692258623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1273937325611117856129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05AtanDown ^ 2) = (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) := pow_two q11EdgeS001G016082P05AtanDown
  have hBridge8 : (q11EdgeS001G016082P05AtanDown ^ 2) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P05AtanDown ^ 2)) = N3.frac (-1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082P05AtanH5_exact : hsum (-q11EdgeS001G016082P05AtanDown ^ 2) 5 1 = q11EdgeS001G016082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35692258623 : Int) * (35692258623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1273937325611117856129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05AtanDown ^ 2) = (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) := pow_two q11EdgeS001G016082P05AtanDown
  have hBridge8 : (q11EdgeS001G016082P05AtanDown ^ 2) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P05AtanDown ^ 2)) = N3.frac (-1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1273937325611117856129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH6)) = q11EdgeS001G016082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P05AtanDown ^ 2) 5 0 q11EdgeS001G016082P05AtanH6 q11EdgeS001G016082P05AtanH5 q11EdgeS001G016082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c4a4c147c50cbd20 : q11EdgeS001G016082P05AtanH4 = N3.frac (3313080568009730169736823) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P05AtanH4_exact : hsum (-q11EdgeS001G016082P05AtanDown ^ 2) 4 2 = q11EdgeS001G016082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35692258623 : Int) * (35692258623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1273937325611117856129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05AtanDown ^ 2) = (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) := pow_two q11EdgeS001G016082P05AtanDown
  have hBridge8 : (q11EdgeS001G016082P05AtanDown ^ 2) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P05AtanDown ^ 2)) = N3.frac (-1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P05AtanH4 = N3.frac (3313080568009730169736823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c4a4c147c50cbd20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1273937325611117856129 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1273937325611117856129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH5) = N3.frac (-1273937325611117856129) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1273937325611117856129 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313080568009730169736823 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH5)) = N3.frac (3313080568009730169736823) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313080568009730169736823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313080568009730169736823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH5)) = q11EdgeS001G016082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P05AtanDown ^ 2) 4 1 q11EdgeS001G016082P05AtanH5 q11EdgeS001G016082P05AtanH4 q11EdgeS001G016082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_155fd673640b3a3a : q11EdgeS001G016082P05AtanH3 = N3.frac (1001499642444061161549235815725942498809525538055) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P05AtanH3_exact : hsum (-q11EdgeS001G016082P05AtanDown ^ 2) 3 3 = q11EdgeS001G016082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35692258623 : Int) * (35692258623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1273937325611117856129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05AtanDown ^ 2) = (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) := pow_two q11EdgeS001G016082P05AtanDown
  have hBridge8 : (q11EdgeS001G016082P05AtanDown ^ 2) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P05AtanDown ^ 2)) = N3.frac (-1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P05AtanH3 = N3.frac (1001499642444061161549235815725942498809525538055) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_155fd673640b3a3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P05AtanH4 = N3.frac (3313080568009730169736823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c4a4c147c50cbd20
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1273937325611117856129 : Int) * (3313080568009730169736823 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-468961888704942102256786680928868171989726463 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH4) = N3.frac (-468961888704942102256786680928868171989726463) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-468961888704942102256786680928868171989726463 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001499642444061161549235815725942498809525538055 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH4)) = N3.frac (1001499642444061161549235815725942498809525538055) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001499642444061161549235815725942498809525538055 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001499642444061161549235815725942498809525538055 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH4)) = q11EdgeS001G016082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P05AtanDown ^ 2) 3 2 q11EdgeS001G016082P05AtanH4 q11EdgeS001G016082P05AtanH3 q11EdgeS001G016082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_70aa52731cae6b2b : q11EdgeS001G016082P05AtanH2 = N3.frac (302765519418716465180925828624664675164975992538247452152569032415391099) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P05AtanH2_exact : hsum (-q11EdgeS001G016082P05AtanDown ^ 2) 2 4 = q11EdgeS001G016082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35692258623 : Int) * (35692258623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1273937325611117856129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05AtanDown ^ 2) = (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) := pow_two q11EdgeS001G016082P05AtanDown
  have hBridge8 : (q11EdgeS001G016082P05AtanDown ^ 2) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P05AtanDown ^ 2)) = N3.frac (-1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P05AtanH2 = N3.frac (302765519418716465180925828624664675164975992538247452152569032415391099) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_70aa52731cae6b2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P05AtanH3 = N3.frac (1001499642444061161549235815725942498809525538055) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_155fd673640b3a3a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1273937325611117856129 : Int) * (1001499642444061161549235815725942498809525538055 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-182263968013668293240685863104888948574560447449911254916406686355585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH3) = N3.frac (-182263968013668293240685863104888948574560447449911254916406686355585) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-182263968013668293240685863104888948574560447449911254916406686355585 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (302765519418716465180925828624664675164975992538247452152569032415391099 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH3)) = N3.frac (302765519418716465180925828624664675164975992538247452152569032415391099) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (302765519418716465180925828624664675164975992538247452152569032415391099 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (302765519418716465180925828624664675164975992538247452152569032415391099 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH3)) = q11EdgeS001G016082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P05AtanDown ^ 2) 2 3 q11EdgeS001G016082P05AtanH3 q11EdgeS001G016082P05AtanH2 q11EdgeS001G016082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1fe68080d8a6309c : q11EdgeS001G016082P05AtanH1 = N3.frac (457746351860346403643386464438005329480292405565496918831316609523472590854289773498983913277967) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P05AtanH1_exact : hsum (-q11EdgeS001G016082P05AtanDown ^ 2) 1 5 = q11EdgeS001G016082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35692258623 : Int) * (35692258623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1273937325611117856129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05AtanDown ^ 2) = (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) := pow_two q11EdgeS001G016082P05AtanDown
  have hBridge8 : (q11EdgeS001G016082P05AtanDown ^ 2) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P05AtanDown ^ 2)) = N3.frac (-1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P05AtanH1 = N3.frac (457746351860346403643386464438005329480292405565496918831316609523472590854289773498983913277967) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1fe68080d8a6309c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P05AtanH2 = N3.frac (302765519418716465180925828624664675164975992538247452152569032415391099) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_70aa52731cae6b2b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1273937325611117856129 : Int) * (302765519418716465180925828624664675164975992538247452152569032415391099 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-385704296095540623722993415619794213794131386521733237331036969027476118798239890003949195771 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH2) = N3.frac (-385704296095540623722993415619794213794131386521733237331036969027476118798239890003949195771) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-385704296095540623722993415619794213794131386521733237331036969027476118798239890003949195771 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (457746351860346403643386464438005329480292405565496918831316609523472590854289773498983913277967 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH2)) = N3.frac (457746351860346403643386464438005329480292405565496918831316609523472590854289773498983913277967) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (457746351860346403643386464438005329480292405565496918831316609523472590854289773498983913277967 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (457746351860346403643386464438005329480292405565496918831316609523472590854289773498983913277967 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH2)) = q11EdgeS001G016082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P05AtanDown ^ 2) 1 4 q11EdgeS001G016082P05AtanH2 q11EdgeS001G016082P05AtanH1 q11EdgeS001G016082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bccf1c929e1ee359 : q11EdgeS001G016082P05AtanH0 = N3.frac (138500681756876161680478690555355786677690469477656706659939014025380556791769465694560777818627238619152475509249455739) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P05AtanH0_exact : hsum (-q11EdgeS001G016082P05AtanDown ^ 2) 0 6 = q11EdgeS001G016082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35692258623 : Int) * (35692258623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1273937325611117856129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P05AtanDown ^ 2) = (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) := pow_two q11EdgeS001G016082P05AtanDown
  have hBridge8 : (q11EdgeS001G016082P05AtanDown ^ 2) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P05AtanDown ^ 2)) = N3.frac (-1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P05AtanH0 = N3.frac (138500681756876161680478690555355786677690469477656706659939014025380556791769465694560777818627238619152475509249455739) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bccf1c929e1ee359
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P05AtanH1 = N3.frac (457746351860346403643386464438005329480292405565496918831316609523472590854289773498983913277967) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1fe68080d8a6309c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1273937325611117856129 : Int) * (457746351860346403643386464438005329480292405565496918831316609523472590854289773498983913277967 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-194380054432405146743530597149733916190212754381665611238978757564383843900715657617439398567664436486855016630536581 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH1) = N3.frac (-194380054432405146743530597149733916190212754381665611238978757564383843900715657617439398567664436486855016630536581) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-194380054432405146743530597149733916190212754381665611238978757564383843900715657617439398567664436486855016630536581 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138500681756876161680478690555355786677690469477656706659939014025380556791769465694560777818627238619152475509249455739 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH1)) = N3.frac (138500681756876161680478690555355786677690469477656706659939014025380556791769465694560777818627238619152475509249455739) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138500681756876161680478690555355786677690469477656706659939014025380556791769465694560777818627238619152475509249455739 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138500681756876161680478690555355786677690469477656706659939014025380556791769465694560777818627238619152475509249455739 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P05AtanDown ^ 2)) * q11EdgeS001G016082P05AtanH1)) = q11EdgeS001G016082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P05AtanDown ^ 2) 0 5 q11EdgeS001G016082P05AtanH1 q11EdgeS001G016082P05AtanH0 q11EdgeS001G016082P05AtanH1_exact hBridge33
theorem q11EdgeS001G016082P05AtanP0_exact : (q11EdgeS001G016082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G016082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0c74caae1bb879ab : q11EdgeS001G016082P05AtanP1 = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P05AtanP1_exact : (q11EdgeS001G016082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G016082P05AtanP1 = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0c74caae1bb879ab
  have hBridge2 : q11EdgeS001G016082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35692258623 : Int) * (35692258623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1273937325611117856129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P05AtanDown ^ 2) = (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) := pow_two q11EdgeS001G016082P05AtanDown
  have hBridge10 : (q11EdgeS001G016082P05AtanDown ^ 2) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1273937325611117856129 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1273937325611117856129 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P05AtanP0 * (q11EdgeS001G016082P05AtanDown ^ 2)) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1273937325611117856129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1273937325611117856129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P05AtanP0 * (q11EdgeS001G016082P05AtanDown ^ 2)) = q11EdgeS001G016082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P05AtanDown ^ 2) 0 q11EdgeS001G016082P05AtanP0 q11EdgeS001G016082P05AtanP1 q11EdgeS001G016082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e828c95371e99a1a : q11EdgeS001G016082P05AtanP2 = N3.frac (1622916309585207319166891263929705142864641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P05AtanP2_exact : (q11EdgeS001G016082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G016082P05AtanP2 = N3.frac (1622916309585207319166891263929705142864641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e828c95371e99a1a
  have hBridge2 : q11EdgeS001G016082P05AtanP1 = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0c74caae1bb879ab
  have hBridge3 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35692258623 : Int) * (35692258623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1273937325611117856129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P05AtanDown ^ 2) = (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) := pow_two q11EdgeS001G016082P05AtanDown
  have hBridge10 : (q11EdgeS001G016082P05AtanDown ^ 2) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1273937325611117856129 : Int) * (1273937325611117856129 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1622916309585207319166891263929705142864641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P05AtanP1 * (q11EdgeS001G016082P05AtanDown ^ 2)) = N3.frac (1622916309585207319166891263929705142864641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1622916309585207319166891263929705142864641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1622916309585207319166891263929705142864641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P05AtanP1 * (q11EdgeS001G016082P05AtanDown ^ 2)) = q11EdgeS001G016082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P05AtanDown ^ 2) 1 q11EdgeS001G016082P05AtanP1 q11EdgeS001G016082P05AtanP2 q11EdgeS001G016082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f3ef3a9a3eca176a : q11EdgeS001G016082P05AtanP3 = N3.frac (2067493663123644007540391035477747597310104107291870069559234689) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P05AtanP3_exact : (q11EdgeS001G016082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G016082P05AtanP3 = N3.frac (2067493663123644007540391035477747597310104107291870069559234689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f3ef3a9a3eca176a
  have hBridge2 : q11EdgeS001G016082P05AtanP2 = N3.frac (1622916309585207319166891263929705142864641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e828c95371e99a1a
  have hBridge3 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35692258623 : Int) * (35692258623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1273937325611117856129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P05AtanDown ^ 2) = (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) := pow_two q11EdgeS001G016082P05AtanDown
  have hBridge10 : (q11EdgeS001G016082P05AtanDown ^ 2) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1622916309585207319166891263929705142864641 : Int) * (1273937325611117856129 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2067493663123644007540391035477747597310104107291870069559234689 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P05AtanP2 * (q11EdgeS001G016082P05AtanDown ^ 2)) = N3.frac (2067493663123644007540391035477747597310104107291870069559234689) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2067493663123644007540391035477747597310104107291870069559234689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2067493663123644007540391035477747597310104107291870069559234689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P05AtanP2 * (q11EdgeS001G016082P05AtanDown ^ 2)) = q11EdgeS001G016082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P05AtanDown ^ 2) 2 q11EdgeS001G016082P05AtanP2 q11EdgeS001G016082P05AtanP3 q11EdgeS001G016082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_28fd418bcb9643ad : q11EdgeS001G016082P05AtanP4 = N3.frac (2633857347917668486186699856528783551117902712868849579899860401732128532115648058881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P05AtanP4_exact : (q11EdgeS001G016082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G016082P05AtanP4 = N3.frac (2633857347917668486186699856528783551117902712868849579899860401732128532115648058881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_28fd418bcb9643ad
  have hBridge2 : q11EdgeS001G016082P05AtanP3 = N3.frac (2067493663123644007540391035477747597310104107291870069559234689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f3ef3a9a3eca176a
  have hBridge3 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35692258623 : Int) * (35692258623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1273937325611117856129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P05AtanDown ^ 2) = (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) := pow_two q11EdgeS001G016082P05AtanDown
  have hBridge10 : (q11EdgeS001G016082P05AtanDown ^ 2) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2067493663123644007540391035477747597310104107291870069559234689 : Int) * (1273937325611117856129 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2633857347917668486186699856528783551117902712868849579899860401732128532115648058881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P05AtanP3 * (q11EdgeS001G016082P05AtanDown ^ 2)) = N3.frac (2633857347917668486186699856528783551117902712868849579899860401732128532115648058881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2633857347917668486186699856528783551117902712868849579899860401732128532115648058881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2633857347917668486186699856528783551117902712868849579899860401732128532115648058881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P05AtanP3 * (q11EdgeS001G016082P05AtanDown ^ 2)) = q11EdgeS001G016082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P05AtanDown ^ 2) 3 q11EdgeS001G016082P05AtanP3 q11EdgeS001G016082P05AtanP4 q11EdgeS001G016082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dcb99c372938e139 : q11EdgeS001G016082P05AtanP5 = N3.frac (3355369185847426167338543093482723169370603829181837496844206342471038167972504345458690199761837078731649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P05AtanP5_exact : (q11EdgeS001G016082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G016082P05AtanP5 = N3.frac (3355369185847426167338543093482723169370603829181837496844206342471038167972504345458690199761837078731649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dcb99c372938e139
  have hBridge2 : q11EdgeS001G016082P05AtanP4 = N3.frac (2633857347917668486186699856528783551117902712868849579899860401732128532115648058881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_28fd418bcb9643ad
  have hBridge3 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35692258623 : Int) * (35692258623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1273937325611117856129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P05AtanDown ^ 2) = (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) := pow_two q11EdgeS001G016082P05AtanDown
  have hBridge10 : (q11EdgeS001G016082P05AtanDown ^ 2) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2633857347917668486186699856528783551117902712868849579899860401732128532115648058881 : Int) * (1273937325611117856129 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3355369185847426167338543093482723169370603829181837496844206342471038167972504345458690199761837078731649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P05AtanP4 * (q11EdgeS001G016082P05AtanDown ^ 2)) = N3.frac (3355369185847426167338543093482723169370603829181837496844206342471038167972504345458690199761837078731649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3355369185847426167338543093482723169370603829181837496844206342471038167972504345458690199761837078731649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3355369185847426167338543093482723169370603829181837496844206342471038167972504345458690199761837078731649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P05AtanP4 * (q11EdgeS001G016082P05AtanDown ^ 2)) = q11EdgeS001G016082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P05AtanDown ^ 2) 4 q11EdgeS001G016082P05AtanP4 q11EdgeS001G016082P05AtanP5 q11EdgeS001G016082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0efb70616ef00e5e : q11EdgeS001G016082P05AtanP6 = N3.frac (4274530047056423973130653205385150945142950391149226569678206828851883436805198064888808337304161517176047941843990519380926721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P05AtanP6_exact : (q11EdgeS001G016082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G016082P05AtanP6 = N3.frac (4274530047056423973130653205385150945142950391149226569678206828851883436805198064888808337304161517176047941843990519380926721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0efb70616ef00e5e
  have hBridge2 : q11EdgeS001G016082P05AtanP5 = N3.frac (3355369185847426167338543093482723169370603829181837496844206342471038167972504345458690199761837078731649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dcb99c372938e139
  have hBridge3 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35692258623 : Int) * (35692258623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1273937325611117856129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P05AtanDown ^ 2) = (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanDown) := pow_two q11EdgeS001G016082P05AtanDown
  have hBridge10 : (q11EdgeS001G016082P05AtanDown ^ 2) = N3.frac (1273937325611117856129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3355369185847426167338543093482723169370603829181837496844206342471038167972504345458690199761837078731649 : Int) * (1273937325611117856129 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4274530047056423973130653205385150945142950391149226569678206828851883436805198064888808337304161517176047941843990519380926721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P05AtanP5 * (q11EdgeS001G016082P05AtanDown ^ 2)) = N3.frac (4274530047056423973130653205385150945142950391149226569678206828851883436805198064888808337304161517176047941843990519380926721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4274530047056423973130653205385150945142950391149226569678206828851883436805198064888808337304161517176047941843990519380926721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4274530047056423973130653205385150945142950391149226569678206828851883436805198064888808337304161517176047941843990519380926721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P05AtanP5 * (q11EdgeS001G016082P05AtanDown ^ 2)) = q11EdgeS001G016082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P05AtanDown ^ 2) 5 q11EdgeS001G016082P05AtanP5 q11EdgeS001G016082P05AtanP6 q11EdgeS001G016082P05AtanP5_exact hBridge19
def q11EdgeS001G016082P05AtanSeries : QI := ⟨((19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519 : Rat) / (715 * 2 ^ 507)), ((19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS001G016082P05AtanShifted : QI := ⟨((19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519 : Rat) / (715 * 2 ^ 507)), ((19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS001G016082P05AtanPositive : QI := ⟨((8605148415855184296072018370004342045671256098083802527706666312147980197478115831064517474639692467110110928951656555442717726317686080296821002746290300719446060319067 : Rat) / (13637542724609375 * 2 ^ 507)), ((8605148415860381513078932795217283436112242063629166585608740286653631346878828229064108565475668561302411467914543607485626820992669192770108655252403177723329481916069 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS001G016082P05AtanValue : QI := ⟨((1655824353779 : Rat) / 1099511627776), ((1655824353781 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c1d990370015b65d : q11EdgeS001G016082P05AtanSeries.lo = N3.frac (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_427b0647fd5f16d9 : q11EdgeS001G016082P05AtanSeries.hi = N3.frac (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P05AtanSeries_exact : atser q11EdgeS001G016082P05AtanRatio = q11EdgeS001G016082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082P05AtanRatio q11EdgeS001G016082P05AtanDown q11EdgeS001G016082P05AtanUp q11EdgeS001G016082P05AtanH0 q11EdgeS001G016082P05AtanP6 q11EdgeS001G016082P05AtanSeries
    q11EdgeS001G016082P05AtanDown_exact q11EdgeS001G016082P05AtanUp_exact q11EdgeS001G016082P05AtanH0_exact q11EdgeS001G016082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P05AtanDown = N3.frac (35692258623) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G016082P05AtanUp = N3.frac (71384517247) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G016082P05AtanH0 = N3.frac (138500681756876161680478690555355786677690469477656706659939014025380556791769465694560777818627238619152475509249455739) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bccf1c929e1ee359
  have hBridge7 : q11EdgeS001G016082P05AtanP6 = N3.frac (4274530047056423973130653205385150945142950391149226569678206828851883436805198064888808337304161517176047941843990519380926721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0efb70616ef00e5e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (35692258623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35692258623 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G016082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (35692258623 : Int) * (138500681756876161680478690555355786677690469477656706659939014025380556791769465694560777818627238619152475509249455739 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (4943402152728241971283207713742146235879746180938810894116989802001507119007574927364789606294485187627123556946805202858379587397 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanH0) = N3.frac (4943402152728241971283207713742146235879746180938810894116989802001507119007574927364789606294485187627123556946805202858379587397) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35692258623 : Int) * (4274530047056423973130653205385150945142950391149226569678206828851883436805198064888808337304161517176047941843990519380926721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (152567631931322244322516477175530743857935071066157204911377688022266121787101206202750482913338751485211559761342573136104130379343365183 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanP6) = N3.frac (152567631931322244322516477175530743857935071066157204911377688022266121787101206202750482913338751485211559761342573136104130379343365183) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (152567631931322244322516477175530743857935071066157204911377688022266121787101206202750482913338751485211559761342573136104130379343365183 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (152567631931322244322516477175530743857935071066157204911377688022266121787101206202750482913338751485211559761342573136104130379343365183 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanP6) / (13 : Rat)) = N3.frac (152567631931322244322516477175530743857935071066157204911377688022266121787101206202750482913338751485211559761342573136104130379343365183) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((4943402152728241971283207713742146235879746180938810894116989802001507119007574927364789606294485187627123556946805202858379587397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (152567631931322244322516477175530743857935071066157204911377688022266121787101206202750482913338751485211559761342573136104130379343365183 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanH0) - ((q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanP6) / (13 : Rat))) = N3.frac (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((4943402152728241971283207713742146235879746180938810894116989802001507119007574927364789606294485187627123556946805202858379587397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (152567631931322244322516477175530743857935071066157204911377688022266121787101206202750482913338751485211559761342573136104130379343365183 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (19422671122308073024761169708775256449061611411745570281925794669051970609122021017627941344881424907340696988977290066252394304235823507012414310544992649 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanH0) + ((q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanP6) / (13 : Rat))) = N3.frac (19422671122308073024761169708775256449061611411745570281925794669051970609122021017627941344881424907340696988977290066252394304235823507012414310544992649) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((71384517247 : Int) * 549755813888 - (35692258623 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G016082P05AtanUp - q11EdgeS001G016082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((19422671122308073024761169708775256449061611411745570281925794669051970609122021017627941344881424907340696988977290066252394304235823507012414310544992649 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanH0) + ((q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P05AtanUp - q11EdgeS001G016082P05AtanDown)) = N3.frac (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G016082P05AtanSeries.lo = N3.frac (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1d990370015b65d
  have hBridge52 : q11EdgeS001G016082P05AtanSeries.hi = N3.frac (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_427b0647fd5f16d9
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanH0) - ((q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanP6) / (13 : Rat))) = q11EdgeS001G016082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanH0) + ((q11EdgeS001G016082P05AtanDown * q11EdgeS001G016082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P05AtanUp - q11EdgeS001G016082P05AtanDown)) = q11EdgeS001G016082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_58833f27b310b788 : q11EdgeS001G016082P05AtanShifted.lo = N3.frac (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5a88bc89be933b8 : q11EdgeS001G016082P05AtanShifted.hi = N3.frac (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P05AtanShifted_exact : atanS q11EdgeS001G016082P05AtanReduced = q11EdgeS001G016082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082P05AtanReduced q11EdgeS001G016082P05AtanRatio q11EdgeS001G016082P05AtanIndex q11EdgeS001G016082P05AtanSeries q11EdgeS001G016082P05AtanShifted
    q11EdgeS001G016082P05AtanIndex_exact q11EdgeS001G016082P05AtanRatio_exact q11EdgeS001G016082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P05AtanSeries.lo = N3.frac (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1d990370015b65d
  have hBridge5 : q11EdgeS001G016082P05AtanSeries.hi = N3.frac (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_427b0647fd5f16d9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G016082P05AtanSeries.lo) = N3.frac (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G016082P05AtanSeries.hi) = N3.frac (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G016082P05AtanShifted.lo = N3.frac (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58833f27b310b788
  have hBridge17 : q11EdgeS001G016082P05AtanShifted.hi = N3.frac (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5a88bc89be933b8
  have hInt18 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G016082P05AtanSeries.lo) = q11EdgeS001G016082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G016082P05AtanSeries.hi) = q11EdgeS001G016082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G016082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c9b36b3a865d7dcd : q11EdgeS001G016082P05AtanPositive.lo = N3.frac (8605148415855184296072018370004342045671256098083802527706666312147980197478115831064517474639692467110110928951656555442717726317686080296821002746290300719446060319067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39611c8eae9abc48 : q11EdgeS001G016082P05AtanPositive.hi = N3.frac (8605148415860381513078932795217283436112242063629166585608740286653631346878828229064108565475668561302411467914543607485626820992669192770108655252403177723329481916069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P05AtanPositive_exact : atanP q11EdgeS001G016082P05AtanMagnitude = q11EdgeS001G016082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082P05AtanMagnitude q11EdgeS001G016082P05AtanReduced q11EdgeS001G016082P05AtanShifted q11EdgeS001G016082P05AtanPositive
    q11EdgeS001G016082P05AtanReduced_exact q11EdgeS001G016082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P05AtanMagnitude = N3.frac (3144474393669197887) (204151353125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (204151353125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204151353124999999 rfl
  have hInt7 : (1 : Int) * 204151353125000000 < (3144474393669197887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2940323040544197886 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082P05AtanShifted.lo = N3.frac (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58833f27b310b788
  have hBridge24 : q11EdgeS001G016082P05AtanShifted.hi = N3.frac (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5a88bc89be933b8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (19422671122580540091835868737759368023683451488480219655949897986052006891608854610554715321735186975662278624643705624815847152791761654303758441891916169 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8605148415855184296072018370004342045671256098083802527706666312147980197478115831064517474639692467110110928951656555442717726317686080296821002746290300719446060319067 : Int) * 100000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P05AtanShifted.hi) = N3.frac (8605148415855184296072018370004342045671256098083802527706666312147980197478115831064517474639692467110110928951656555442717726317686080296821002746290300719446060319067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (19422671122308056242321657263328380972249122103363745909067977391759430357576338568354544763748742604787576521714626692980820556552778535558072582774822519 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8605148415860381513078932795217283436112242063629166585608740286653631346878828229064108565475668561302411467914543607485626820992669192770108655252403177723329481916069 : Int) * 200000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P05AtanShifted.lo) = N3.frac (8605148415860381513078932795217283436112242063629166585608740286653631346878828229064108565475668561302411467914543607485626820992669192770108655252403177723329481916069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082P05AtanPositive.lo = N3.frac (8605148415855184296072018370004342045671256098083802527706666312147980197478115831064517474639692467110110928951656555442717726317686080296821002746290300719446060319067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9b36b3a865d7dcd
  have hBridge46 : q11EdgeS001G016082P05AtanPositive.hi = N3.frac (8605148415860381513078932795217283436112242063629166585608740286653631346878828229064108565475668561302411467914543607485626820992669192770108655252403177723329481916069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39611c8eae9abc48
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8605148415855184296072018370004342045671256098083802527706666312147980197478115831064517474639692467110110928951656555442717726317686080296821002746290300719446060319067 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8605148415855184296072018370004342045671256098083802527706666312147980197478115831064517474639692467110110928951656555442717726317686080296821002746290300719446060319067 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P05AtanShifted.hi) = q11EdgeS001G016082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8605148415860381513078932795217283436112242063629166585608740286653631346878828229064108565475668561302411467914543607485626820992669192770108655252403177723329481916069 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8605148415860381513078932795217283436112242063629166585608740286653631346878828229064108565475668561302411467914543607485626820992669192770108655252403177723329481916069 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P05AtanShifted.lo) = q11EdgeS001G016082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082P05AtanValue_exact : atanI q11EdgeS001G016082P05AtanArgument = q11EdgeS001G016082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082P05AtanArgument q11EdgeS001G016082P05AtanMagnitude q11EdgeS001G016082P05AtanPositive q11EdgeS001G016082P05AtanValue
    q11EdgeS001G016082P05AtanMagnitude_exact q11EdgeS001G016082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P05AtanArgument = N3.frac (3144474393669197887) (204151353125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (204151353125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204151353124999999 rfl
  have hInt7 : (0 : Int) * 204151353125000000 ≤ (3144474393669197887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3144474393669197887 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P05AtanPositive.lo = N3.frac (8605148415855184296072018370004342045671256098083802527706666312147980197478115831064517474639692467110110928951656555442717726317686080296821002746290300719446060319067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9b36b3a865d7dcd
  have hBridge10 : q11EdgeS001G016082P05AtanPositive.hi = N3.frac (8605148415860381513078932795217283436112242063629166585608740286653631346878828229064108565475668561302411467914543607485626820992669192770108655252403177723329481916069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39611c8eae9abc48
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1655824353779 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8605148415855184296072018370004342045671256098083802527706666312147980197478115831064517474639692467110110928951656555442717726317686080296821002746290300719446060319067 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3466987220297010341817444153259815361227203765585667749928922642516516119844348982128004470380399956485077717161042148700390714868700283901791979117081678447639099604992 rfl
  have hInt13 : (8605148415855184296072018370004342045671256098083802527706666312147980197478115831064517474639692467110110928951656555442717726317686080296821002746290300719446060319067 : Int) * 1099511627776 < ((1655824353779 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2247061326201381838503431416153596244815030274748295444603678256381764310891350008940203820667015747525869497563580533847437259814668993522841559033318321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS001G016082P05AtanPositive.lo) = N3.frac (1655824353779) 1099511627776 := root129_rdn_cert (1655824353779 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1655824353781 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8605148415860381513078932795217283436112242063629166585608740286653631346878828229064108565475668561302411467914543607485626820992669192770108655252403177723329481916069 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3467339204976208474513172208499649198339256599685775870470741932000891307663416458511348126532049813760183946569424350637738401000727131755173625901020431907781601132543 rfl
  have hInt17 : (8605148415860381513078932795217283436112242063629166585608740286653631346878828229064108565475668561302411467914543607485626820992669192770108655252403177723329481916069 : Int) * 1099511627776 ≤ (1655824353781 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2246709341522183705807703360913762407702977440648187324061858966897389123072282532556860164515365890250763268155198331910089573682642145669459912249379568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS001G016082P05AtanPositive.hi) = N3.frac (1655824353781) 1099511627776 := root129_rup_cert (1655824353781 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082P05AtanValue.lo = N3.frac (1655824353779) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G016082P05AtanValue.hi = N3.frac (1655824353781) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1655824353779 : Int) * 1099511627776 = (1655824353779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082P05AtanPositive.lo) = q11EdgeS001G016082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1655824353781 : Int) * 1099511627776 = (1655824353781 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082P05AtanPositive.hi) = q11EdgeS001G016082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082P05 : EV := ⟨⟨((-800786089273 : Rat) / 1099511627776), ((-400393044635 : Rat) / 549755813888)⟩, ⟨((934909063707 : Rat) / 2199023255552), ((934909063709 : Rat) / 2199023255552)⟩, ⟨((1655824353779 : Rat) / 1099511627776), ((1655824353781 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G016082P05AtU_exact : edge q11EdgeS001G016082P05U q11EdgeS001G016082Y = q11EdgeS001G016082P05 := by
  refine q11Edge082_exact q11EdgeS001G016082P05U q11EdgeS001G016082Y q11EdgeS001G016082P05LogArgument q11EdgeS001G016082P05AtanArgument q11EdgeS001G016082P05LogValue q11EdgeS001G016082P05AtanValue q11EdgeS001G016082P05
    q11EdgeS001G016082P05LogArgument_exact q11EdgeS001G016082P05AtanArgument_exact q11EdgeS001G016082P05LogValue_exact q11EdgeS001G016082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P05U = N3.frac (59745013479714759853) (39135948127472922500) := rfl
  have hBridge5 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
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
  have hInt17 : 0 < (39135948127472922500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39135948127472922499 rfl
  have hInt18 : (0 : Int) * 39135948127472922500 ≤ (59745013479714759853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59745013479714759853 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082P05LogValue.lo = N3.frac (934909063707) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G016082P05LogValue.hi = N3.frac (934909063709) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (934909063707 : Int) * (2199023255552 : Int) = (934909063707 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P05LogValue.lo) = N3.frac (934909063707) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (934909063709 : Int) * (2199023255552 : Int) = (934909063709 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P05LogValue.hi) = N3.frac (934909063709) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082P05AtanValue.lo = N3.frac (1655824353779) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G016082P05AtanValue.hi = N3.frac (1655824353781) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((934909063707 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1264114191845 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1264114191845) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17212172012077940865335558144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59745013479714759853 : Int) * (-1264114191845 : Int) * (17212172012077940865335558144000 : Int) = (-15104903886335650990538669199757 : Int) * 39135948127472922500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P05LogValue.lo) - (1 : Rat))) = N3.frac (-15104903886335650990538669199757) (17212172012077940865335558144000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (1655824353779 : Int) * (1075760750754871304083472384 : Int) = (160568421621622989674453125 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082P05AtanValue.lo) = N3.frac (160568421621622989674453125) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17212172012077940865335558144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17212172012077940865335558144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-15104903886335650990538669199757 : Int) * 1075760750754871304083472384 + (160568421621622989674453125 : Int) * 17212172012077940865335558144000) * (17212172012077940865335558144000 : Int) = (-12535809140389683155747419199757 : Int) * 17212172012077940865335558144000 * 1075760750754871304083472384 := rfl
  have hBridge57 : ((q11EdgeS001G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P05AtanValue.lo)) = N3.frac (-12535809140389683155747419199757) (17212172012077940865335558144000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((934909063709 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1264114191843 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1264114191843) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86060860060389704326677790720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (59745013479714759853 : Int) * (-1264114191843 : Int) * (86060860060389704326677790720000 : Int) = (-75524519431558764925733916479079 : Int) * 39135948127472922500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P05LogValue.hi) - (1 : Rat))) = N3.frac (-75524519431558764925733916479079) (86060860060389704326677790720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (1655824353781 : Int) * (1075760750754871304083472384 : Int) = (160568421621816933459921875 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082P05AtanValue.hi) = N3.frac (160568421621816933459921875) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86060860060389704326677790720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86060860060389704326677790720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-75524519431558764925733916479079 : Int) * 1075760750754871304083472384 + (160568421621816933459921875 : Int) * 86060860060389704326677790720000) * (86060860060389704326677790720000 : Int) = (-62679045701813410248940166479079 : Int) * 86060860060389704326677790720000 * 1075760750754871304083472384 := rfl
  have hBridge77 : ((q11EdgeS001G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P05AtanValue.hi)) = N3.frac (-62679045701813410248940166479079) (86060860060389704326677790720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17212172012077940865335558144000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-800786089273 : Int) * 17212172012077940865335558144000 ≤ (-12535809140389683155747419199757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6958154489881720766611815661568 rfl
  have hInt80 : (-12535809140389683155747419199757 : Int) * 1099511627776 < ((-800786089273 : Int)+1) * 17212172012077940865335558144000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10254017522196220098723742482431 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P05AtanValue.lo))) = N3.frac (-800786089273) 1099511627776 := root129_rdn_cert (-800786089273 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86060860060389704326677790720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-800786089270 : Int)-1) * 86060860060389704326677790720000 < (-62679045701813410248940166479079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11109202154412442118393425821695 rfl
  have hInt84 : (-62679045701813410248940166479079 : Int) * 1099511627776 ≤ (-800786089270 : Int) * 86060860060389704326677790720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74951657905977262208284364898304 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P05AtanValue.hi))) = N3.frac (-800786089270) 1099511627776 := root129_rup_cert (-800786089270 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082P05.g.lo = N3.frac (-800786089273) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-800786089273 : Int) * 1099511627776 = (-800786089273 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P05AtanValue.lo))) = q11EdgeS001G016082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082P05.g.hi = N3.frac (-400393044635) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-800786089270 : Int) * 549755813888 = (-400393044635 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P05AtanValue.hi))) = q11EdgeS001G016082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082P05.l.lo = N3.frac (934909063707) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (934909063707 : Int) * 2199023255552 = (934909063707 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P05LogValue.lo) = q11EdgeS001G016082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082P05.l.hi = N3.frac (934909063709) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (934909063709 : Int) * 2199023255552 = (934909063709 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P05LogValue.hi) = q11EdgeS001G016082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082P05.a.lo = N3.frac (1655824353779) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1655824353779 : Int) * 1099511627776 = (1655824353779 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G016082P05AtanValue.lo = q11EdgeS001G016082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082P05.a.hi = N3.frac (1655824353781) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1655824353781 : Int) * 1099511627776 = (1655824353781 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G016082P05AtanValue.hi = q11EdgeS001G016082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082P05_exact : edge (q11EdgeS001G016082X - pinnedEdge 5) q11EdgeS001G016082Y = q11EdgeS001G016082P05 := by
  rw [q11EdgeS001G016082P05U_exact]
  exact q11EdgeS001G016082P05AtU_exact

end Li2Lean.P0.Q11Data
end
