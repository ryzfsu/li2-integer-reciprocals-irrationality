/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G033.Coordinates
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
def q11EdgeS002G033082P03U : Rat := ((33864889082543151 : Rat) / 19218764272370000)
def q11EdgeS002G033082P03LogArgument : Rat := ((1161361887564847968302350753571301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082P03AtanArgument : Rat := ((11288296360847717 : Rat) / 1270659277343750)
theorem q11EdgeS002G033082P03U_exact : q11EdgeS002G033082X - pinnedEdge 3 = q11EdgeS002G033082P03U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 32 - (20 : Int) * 19218764272370000) * (19218764272370000 : Int) = (33864889082543151 : Int) * 19218764272370000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G033082X - pinnedEdge 3) = N3.frac (33864889082543151) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082P03U = N3.frac (33864889082543151) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (33864889082543151 : Int) * 19218764272370000 = (33864889082543151 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X - pinnedEdge 3) = q11EdgeS002G033082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082P03LogArgument_exact : q11EdgeS002G033082P03U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082P03LogArgument := by
  have hBridge1 : q11EdgeS002G033082P03U = N3.frac (33864889082543151) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33864889082543151 : Int) * (33864889082543151 : Int) * (369360900156925575545416900000000 : Int) = (1146830712572950299463849777008801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082P03U * q11EdgeS002G033082P03U) = N3.frac (1146830712572950299463849777008801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03U ^ 2) = (q11EdgeS002G033082P03U * q11EdgeS002G033082P03U) := pow_two q11EdgeS002G033082P03U
  have hBridge8 : (q11EdgeS002G033082P03U ^ 2) = N3.frac (1146830712572950299463849777008801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt10 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3049582265625 : Int) * (3049582265625 : Int) * (236390976100432368349066816 : Int) = (9299951994814508056640625 : Int) * 15375011417896 * 15375011417896 := rfl
  have hBridge14 : (q11EdgeS002G033082Y * q11EdgeS002G033082Y) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G033082Y ^ 2) = (q11EdgeS002G033082Y * q11EdgeS002G033082Y) := pow_two q11EdgeS002G033082Y
  have hBridge16 : (q11EdgeS002G033082Y ^ 2) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := hBridge15.trans hBridge14
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1146830712572950299463849777008801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (1161361887564847968302350753571301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082P03U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (1161361887564847968302350753571301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082P03LogArgument = N3.frac (1161361887564847968302350753571301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1161361887564847968302350753571301 : Int) * 369360900156925575545416900000000 = (1161361887564847968302350753571301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082P03U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082P03AtanArgument_exact : q11EdgeS002G033082P03U / q11EdgeS002G033082Y = q11EdgeS002G033082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G033082P03U = N3.frac (33864889082543151) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33864889082543151 : Int) * 15375011417896 * (1270659277343750 : Int) = (11288296360847717 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082P03U / q11EdgeS002G033082Y) = N3.frac (11288296360847717) (1270659277343750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082P03AtanArgument = N3.frac (11288296360847717) (1270659277343750) := rfl
  have hInt10 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11288296360847717 : Int) * 1270659277343750 = (11288296360847717 : Int) * 1270659277343750 := rfl
  have hBridge13 : (q11EdgeS002G033082P03U / q11EdgeS002G033082Y) = q11EdgeS002G033082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082P03LogK : Int := 2
def q11EdgeS002G033082P03LogDown : Rat := ((216071005839 : Rat) / 274877906944)
def q11EdgeS002G033082P03LogUp : Rat := ((864284023357 : Rat) / 1099511627776)
def q11EdgeS002G033082P03LogY : Rat := ((-58806901105 : Rat) / 490948912783)
theorem q11EdgeS002G033082P03LogK_exact : logRed q11EdgeS002G033082P03LogArgument = q11EdgeS002G033082P03LogK := by
  have hBridge1 : q11EdgeS002G033082P03LogArgument = N3.frac (1161361887564847968302350753571301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-63454774249880419178067966881299 : Int) * 1161361887564847968302350753571301 + (199517481050465920756379752747066 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082P03LogArgument.num = (1161361887564847968302350753571301 : Int) ∧ q11EdgeS002G033082P03LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (-63454774249880419178067966881299) (199517481050465920756379752747066) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 1161361887564847968302350753571301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1161361887564847968302350753571301 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1161361887564847968302350753571301 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (738721800313851151090833800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1161361887564847968302350753571301 : Int) * 1 * (738721800313851151090833800000000 : Int) = (1161361887564847968302350753571301 : Int) * 369360900156925575545416900000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082P03LogArgument / pow2z (1 : Int)) = N3.frac (1161361887564847968302350753571301) (738721800313851151090833800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (738721800313851151090833800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 738721800313851151090833799999999 rfl
  have hInt41 : (4 : Int) * 738721800313851151090833800000000 < (1161361887564847968302350753571301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529198461439139300543717060713902 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G033082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (109 : Int) - 108 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G033082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1161361887564847968302350753571301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G033082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G033082P03LogDown_exact : rdn (q11EdgeS002G033082P03LogArgument / pow2z q11EdgeS002G033082P03LogK) = q11EdgeS002G033082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G033082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P03LogArgument = N3.frac (1161361887564847968302350753571301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1477443600627702302181667600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1161361887564847968302350753571301 : Int) * 1 * (1477443600627702302181667600000000 : Int) = (1161361887564847968302350753571301 : Int) * 369360900156925575545416900000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P03LogArgument / pow2z q11EdgeS002G033082P03LogK) = N3.frac (1161361887564847968302350753571301) (1477443600627702302181667600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1477443600627702302181667600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (864284023356 : Int) * 1477443600627702302181667600000000 ≤ (1161361887564847968302350753571301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1348089586688758633052942188056576 rfl
  have hInt18 : (1161361887564847968302350753571301 : Int) * 1099511627776 < ((864284023356 : Int)+1) * 1477443600627702302181667600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129354013938943669128725411943423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082P03LogArgument / pow2z q11EdgeS002G033082P03LogK)) = N3.frac (864284023356) 1099511627776 := root129_rdn_cert (864284023356 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P03LogDown = N3.frac (216071005839) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864284023356 : Int) * 274877906944 = (216071005839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082P03LogArgument / pow2z q11EdgeS002G033082P03LogK)) = q11EdgeS002G033082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P03LogUp_exact : rup (q11EdgeS002G033082P03LogArgument / pow2z q11EdgeS002G033082P03LogK) = q11EdgeS002G033082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G033082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P03LogArgument = N3.frac (1161361887564847968302350753571301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1477443600627702302181667600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1161361887564847968302350753571301 : Int) * 1 * (1477443600627702302181667600000000 : Int) = (1161361887564847968302350753571301 : Int) * 369360900156925575545416900000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P03LogArgument / pow2z q11EdgeS002G033082P03LogK) = N3.frac (1161361887564847968302350753571301) (1477443600627702302181667600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1477443600627702302181667600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((864284023357 : Int)-1) * 1477443600627702302181667600000000 < (1161361887564847968302350753571301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1348089586688758633052942188056575 rfl
  have hInt18 : (1161361887564847968302350753571301 : Int) * 1099511627776 ≤ (864284023357 : Int) * 1477443600627702302181667600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129354013938943669128725411943424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082P03LogArgument / pow2z q11EdgeS002G033082P03LogK)) = N3.frac (864284023357) 1099511627776 := root129_rup_cert (864284023357 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P03LogUp = N3.frac (864284023357) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864284023357 : Int) * 1099511627776 = (864284023357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082P03LogArgument / pow2z q11EdgeS002G033082P03LogK)) = q11EdgeS002G033082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P03LogY_exact : logCoordinate q11EdgeS002G033082P03LogDown = q11EdgeS002G033082P03LogY := by
  have hBridge1 : q11EdgeS002G033082P03LogDown = N3.frac (216071005839) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((216071005839 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-58806901105 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082P03LogDown - (1 : Rat)) = N3.frac (-58806901105) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((216071005839 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (490948912783 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082P03LogDown + (1 : Rat)) = N3.frac (490948912783) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-58806901105 : Int) * 274877906944 * (490948912783 : Int) = (-58806901105 : Int) * 274877906944 * (490948912783 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082P03LogDown - (1 : Rat)) / (q11EdgeS002G033082P03LogDown + (1 : Rat))) = N3.frac (-58806901105) (490948912783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082P03LogDown = ((q11EdgeS002G033082P03LogDown - (1 : Rat)) / (q11EdgeS002G033082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082P03LogDown = N3.frac (-58806901105) (490948912783) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hInt23 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-58806901105 : Int) * 490948912783 = (-58806901105 : Int) * 490948912783 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082P03LogDown = q11EdgeS002G033082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082P03LogH0 : Rat := ((80926041918718438083714147324952678794626450273170636353934534008926704115211459923725741267177101827341025108007914276 : Rat) / 80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451)
def q11EdgeS002G033082P03LogH1 : Rat := ((112348031280352586634697267778243696713356259389698576343063475858321942869300108057526738954433 : Rat) / 334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859)
def q11EdgeS002G033082P03LogH2 : Rat := ((1400654171764222038461846632224149375769528298700182438907917056692849056 : Rat) / 6931432759620060871798510240329299491415661575195100994328835120335384655)
def q11EdgeS002G033082P03LogH3 : Rat := ((830918130259822797215450177139844861869374284697 : Rat) / 5751490476884053428068994858543851556006941494179)
def q11EdgeS002G033082P03LogH4 : Rat := ((2682463449149066400845204 : Rat) / 23862052661318164339703811)
def q11EdgeS002G033082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P03LogP1 : Rat := ((3458251617573250221025 : Rat) / 241030834962809740805089)
def q11EdgeS002G033082P03LogP2 : Rat := ((11959504250448001696939243110755211352050625 : Rat) / 58095863402869226546151463217614662181888297921)
def q11EdgeS002G033082P03LogP3 : Rat := ((41358974919485963297777625366565315928642463634344234868239390625 : Rat) / 14002894463878910852118202505715756548314467828676971705714818424919969)
def q11EdgeS002G033082P03LogP4 : Rat := ((143029741916483818897304885470180783179026870479527892374305011991153633053392562890625 : Rat) / 3375129344524839946985970866574472030597725088322322538915631512805381826750788324598452922241)
def q11EdgeS002G033082P03LogP5 : Rat := ((494632836343764676822712833392968596083789520326361654846845689010834201357013573444867132693766994150390625 : Rat) / 813510244018302915524155426023482978417773601957695911892816412689992250703189226263051424076122862921741292054084449)
def q11EdgeS002G033082P03LogP6 : Rat := ((1710564806390668944249914832277093070319608224542210852547565540146235561111324904204197407899568427810277853124451932871337890625 : Rat) / 196081053366530650178965663663570931278525619829709579053055681914661937820186598043723595365465197340750382171792601185559355358264054960961)
theorem q11EdgeS002G033082P03LogH6_exact : hsum (q11EdgeS002G033082P03LogY ^ 2) 6 0 = q11EdgeS002G033082P03LogH6 := by
  have hBridge1 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hInt2 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58806901105 : Int) * (-58806901105 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 490948912783 * 490948912783 := rfl
  have hBridge6 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03LogY ^ 2) = (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) := pow_two q11EdgeS002G033082P03LogY
  have hBridge8 : (q11EdgeS002G033082P03LogY ^ 2) = N3.frac (3458251617573250221025) (241030834962809740805089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082P03LogH5_exact : hsum (q11EdgeS002G033082P03LogY ^ 2) 5 1 = q11EdgeS002G033082P03LogH5 := by
  have hBridge1 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hInt2 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58806901105 : Int) * (-58806901105 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 490948912783 * 490948912783 := rfl
  have hBridge6 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03LogY ^ 2) = (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) := pow_two q11EdgeS002G033082P03LogY
  have hBridge8 : (q11EdgeS002G033082P03LogY ^ 2) = N3.frac (3458251617573250221025) (241030834962809740805089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3458251617573250221025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 241030834962809740805089 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH6)) = q11EdgeS002G033082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P03LogY ^ 2) 5 0 q11EdgeS002G033082P03LogH6 q11EdgeS002G033082P03LogH5 q11EdgeS002G033082P03LogH6_exact hBridge32
theorem q11EdgeS002G033082P03LogH4_exact : hsum (q11EdgeS002G033082P03LogY ^ 2) 4 2 = q11EdgeS002G033082P03LogH4 := by
  have hBridge1 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hInt2 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58806901105 : Int) * (-58806901105 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 490948912783 * 490948912783 := rfl
  have hBridge6 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03LogY ^ 2) = (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) := pow_two q11EdgeS002G033082P03LogY
  have hBridge8 : (q11EdgeS002G033082P03LogY ^ 2) = N3.frac (3458251617573250221025) (241030834962809740805089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P03LogH4 = N3.frac (2682463449149066400845204) (23862052661318164339703811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2651339184590907148855979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3458251617573250221025 : Int) * (1 : Int) * (2651339184590907148855979 : Int) = (3458251617573250221025 : Int) * 241030834962809740805089 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH5) = N3.frac (3458251617573250221025) (2651339184590907148855979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2651339184590907148855979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23862052661318164339703811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2651339184590907148855979 + (3458251617573250221025 : Int) * 9) * (23862052661318164339703811 : Int) = (2682463449149066400845204 : Int) * 9 * 2651339184590907148855979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH5)) = N3.frac (2682463449149066400845204) (23862052661318164339703811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23862052661318164339703811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23862052661318164339703811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2682463449149066400845204 : Int) * 23862052661318164339703811 = (2682463449149066400845204 : Int) * 23862052661318164339703811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH5)) = q11EdgeS002G033082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P03LogY ^ 2) 4 1 q11EdgeS002G033082P03LogH5 q11EdgeS002G033082P03LogH4 q11EdgeS002G033082P03LogH5_exact hBridge32
theorem q11EdgeS002G033082P03LogH3_exact : hsum (q11EdgeS002G033082P03LogY ^ 2) 3 3 = q11EdgeS002G033082P03LogH3 := by
  have hBridge1 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hInt2 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58806901105 : Int) * (-58806901105 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 490948912783 * 490948912783 := rfl
  have hBridge6 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03LogY ^ 2) = (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) := pow_two q11EdgeS002G033082P03LogY
  have hBridge8 : (q11EdgeS002G033082P03LogY ^ 2) = N3.frac (3458251617573250221025) (241030834962809740805089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P03LogH3 = N3.frac (830918130259822797215450177139844861869374284697) (5751490476884053428068994858543851556006941494179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P03LogH4 = N3.frac (2682463449149066400845204) (23862052661318164339703811) := rfl
  have hInt19 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23862052661318164339703811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5751490476884053428068994858543851556006941494179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3458251617573250221025 : Int) * (2682463449149066400845204 : Int) * (5751490476884053428068994858543851556006941494179 : Int) = (9276633562100878919879483062151782439811214100 : Int) * 241030834962809740805089 * 23862052661318164339703811 := rfl
  have hBridge23 : ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH4) = N3.frac (9276633562100878919879483062151782439811214100) (5751490476884053428068994858543851556006941494179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5751490476884053428068994858543851556006941494179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5751490476884053428068994858543851556006941494179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5751490476884053428068994858543851556006941494179 + (9276633562100878919879483062151782439811214100 : Int) * 7) * (5751490476884053428068994858543851556006941494179 : Int) = (830918130259822797215450177139844861869374284697 : Int) * 7 * 5751490476884053428068994858543851556006941494179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH4)) = N3.frac (830918130259822797215450177139844861869374284697) (5751490476884053428068994858543851556006941494179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5751490476884053428068994858543851556006941494179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5751490476884053428068994858543851556006941494179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (830918130259822797215450177139844861869374284697 : Int) * 5751490476884053428068994858543851556006941494179 = (830918130259822797215450177139844861869374284697 : Int) * 5751490476884053428068994858543851556006941494179 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH4)) = q11EdgeS002G033082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P03LogY ^ 2) 3 2 q11EdgeS002G033082P03LogH4 q11EdgeS002G033082P03LogH3 q11EdgeS002G033082P03LogH4_exact hBridge32
theorem q11EdgeS002G033082P03LogH2_exact : hsum (q11EdgeS002G033082P03LogY ^ 2) 2 4 = q11EdgeS002G033082P03LogH2 := by
  have hBridge1 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hInt2 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58806901105 : Int) * (-58806901105 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 490948912783 * 490948912783 := rfl
  have hBridge6 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03LogY ^ 2) = (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) := pow_two q11EdgeS002G033082P03LogY
  have hBridge8 : (q11EdgeS002G033082P03LogY ^ 2) = N3.frac (3458251617573250221025) (241030834962809740805089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P03LogH2 = N3.frac (1400654171764222038461846632224149375769528298700182438907917056692849056) (6931432759620060871798510240329299491415661575195100994328835120335384655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P03LogH3 = N3.frac (830918130259822797215450177139844861869374284697) (5751490476884053428068994858543851556006941494179) := rfl
  have hInt19 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5751490476884053428068994858543851556006941494179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1386286551924012174359702048065859898283132315039020198865767024067076931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3458251617573250221025 : Int) * (830918130259822797215450177139844861869374284697 : Int) * (1386286551924012174359702048065859898283132315039020198865767024067076931 : Int) = (2873523968041972820428916831657895497279196732232448008430006525154425 : Int) * 241030834962809740805089 * 5751490476884053428068994858543851556006941494179 := rfl
  have hBridge23 : ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH3) = N3.frac (2873523968041972820428916831657895497279196732232448008430006525154425) (1386286551924012174359702048065859898283132315039020198865767024067076931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1386286551924012174359702048065859898283132315039020198865767024067076931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6931432759620060871798510240329299491415661575195100994328835120335384655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1386286551924012174359702048065859898283132315039020198865767024067076931 + (2873523968041972820428916831657895497279196732232448008430006525154425 : Int) * 5) * (6931432759620060871798510240329299491415661575195100994328835120335384655 : Int) = (1400654171764222038461846632224149375769528298700182438907917056692849056 : Int) * 5 * 1386286551924012174359702048065859898283132315039020198865767024067076931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH3)) = N3.frac (1400654171764222038461846632224149375769528298700182438907917056692849056) (6931432759620060871798510240329299491415661575195100994328835120335384655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6931432759620060871798510240329299491415661575195100994328835120335384655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6931432759620060871798510240329299491415661575195100994328835120335384655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1400654171764222038461846632224149375769528298700182438907917056692849056 : Int) * 6931432759620060871798510240329299491415661575195100994328835120335384655 = (1400654171764222038461846632224149375769528298700182438907917056692849056 : Int) * 6931432759620060871798510240329299491415661575195100994328835120335384655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH3)) = q11EdgeS002G033082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P03LogY ^ 2) 2 3 q11EdgeS002G033082P03LogH3 q11EdgeS002G033082P03LogH2 q11EdgeS002G033082P03LogH3_exact hBridge32
theorem q11EdgeS002G033082P03LogH1_exact : hsum (q11EdgeS002G033082P03LogY ^ 2) 1 5 = q11EdgeS002G033082P03LogH1 := by
  have hBridge1 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hInt2 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58806901105 : Int) * (-58806901105 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 490948912783 * 490948912783 := rfl
  have hBridge6 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03LogY ^ 2) = (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) := pow_two q11EdgeS002G033082P03LogY
  have hBridge8 : (q11EdgeS002G033082P03LogY ^ 2) = N3.frac (3458251617573250221025) (241030834962809740805089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P03LogH1 = N3.frac (112348031280352586634697267778243696713356259389698576343063475858321942869300108057526738954433) (334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P03LogH2 = N3.frac (1400654171764222038461846632224149375769528298700182438907917056692849056) (6931432759620060871798510240329299491415661575195100994328835120335384655) := rfl
  have hInt19 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6931432759620060871798510240329299491415661575195100994328835120335384655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3458251617573250221025 : Int) * (1400654171764222038461846632224149375769528298700182438907917056692849056 : Int) * (334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859 : Int) = (968762911032868384160229181286119703631331475061932558847635935744342586524093345777792520480 : Int) * 241030834962809740805089 * 6931432759620060871798510240329299491415661575195100994328835120335384655 := rfl
  have hBridge23 : ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH2) = N3.frac (968762911032868384160229181286119703631331475061932558847635935744342586524093345777792520480) (334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859 + (968762911032868384160229181286119703631331475061932558847635935744342586524093345777792520480 : Int) * 3) * (334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859 : Int) = (112348031280352586634697267778243696713356259389698576343063475858321942869300108057526738954433 : Int) * 3 * 334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH2)) = N3.frac (112348031280352586634697267778243696713356259389698576343063475858321942869300108057526738954433) (334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112348031280352586634697267778243696713356259389698576343063475858321942869300108057526738954433 : Int) * 334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859 = (112348031280352586634697267778243696713356259389698576343063475858321942869300108057526738954433 : Int) * 334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH2)) = q11EdgeS002G033082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P03LogY ^ 2) 1 4 q11EdgeS002G033082P03LogH2 q11EdgeS002G033082P03LogH1 q11EdgeS002G033082P03LogH2_exact hBridge32
theorem q11EdgeS002G033082P03LogH0_exact : hsum (q11EdgeS002G033082P03LogY ^ 2) 0 6 = q11EdgeS002G033082P03LogH0 := by
  have hBridge1 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hInt2 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58806901105 : Int) * (-58806901105 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 490948912783 * 490948912783 := rfl
  have hBridge6 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03LogY ^ 2) = (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) := pow_two q11EdgeS002G033082P03LogY
  have hBridge8 : (q11EdgeS002G033082P03LogY ^ 2) = N3.frac (3458251617573250221025) (241030834962809740805089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P03LogH0 = N3.frac (80926041918718438083714147324952678794626450273170636353934534008926704115211459923725741267177101827341025108007914276) (80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P03LogH1 = N3.frac (112348031280352586634697267778243696713356259389698576343063475858321942869300108057526738954433) (334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859) := rfl
  have hInt19 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3458251617573250221025 : Int) * (112348031280352586634697267778243696713356259389698576343063475858321942869300108057526738954433 : Int) * (80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451 : Int) = (388527760906449446822760148627863931266863679358741076545709152617471295595726523683650283640938398088637194653553825 : Int) * 241030834962809740805089 * 334137805107959154751611115790872731029174783743909931352647519767732800848328044135246839301859 := rfl
  have hBridge23 : ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH1) = N3.frac (388527760906449446822760148627863931266863679358741076545709152617471295595726523683650283640938398088637194653553825) (80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451 + (388527760906449446822760148627863931266863679358741076545709152617471295595726523683650283640938398088637194653553825 : Int) * 1) * (80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451 : Int) = (80926041918718438083714147324952678794626450273170636353934534008926704115211459923725741267177101827341025108007914276 : Int) * 1 * 80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH1)) = N3.frac (80926041918718438083714147324952678794626450273170636353934534008926704115211459923725741267177101827341025108007914276) (80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80926041918718438083714147324952678794626450273170636353934534008926704115211459923725741267177101827341025108007914276 : Int) * 80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451 = (80926041918718438083714147324952678794626450273170636353934534008926704115211459923725741267177101827341025108007914276 : Int) * 80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P03LogY ^ 2) * q11EdgeS002G033082P03LogH1)) = q11EdgeS002G033082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P03LogY ^ 2) 0 5 q11EdgeS002G033082P03LogH1 q11EdgeS002G033082P03LogH0 q11EdgeS002G033082P03LogH1_exact hBridge32
theorem q11EdgeS002G033082P03LogP0_exact : (q11EdgeS002G033082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P03LogP0 := by
  have hBridge1 : q11EdgeS002G033082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082P03LogP1_exact : (q11EdgeS002G033082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P03LogP1 := by
  have hBridge1 : q11EdgeS002G033082P03LogP1 = N3.frac (3458251617573250221025) (241030834962809740805089) := rfl
  have hBridge2 : q11EdgeS002G033082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hInt4 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58806901105 : Int) * (-58806901105 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 490948912783 * 490948912783 := rfl
  have hBridge8 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P03LogY ^ 2) = (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) := pow_two q11EdgeS002G033082P03LogY
  have hBridge10 : (q11EdgeS002G033082P03LogY ^ 2) = N3.frac (3458251617573250221025) (241030834962809740805089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3458251617573250221025 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 1 * 241030834962809740805089 := rfl
  have hBridge15 : (q11EdgeS002G033082P03LogP0 * (q11EdgeS002G033082P03LogY ^ 2)) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3458251617573250221025 : Int) * 241030834962809740805089 = (3458251617573250221025 : Int) * 241030834962809740805089 := rfl
  have hBridge19 : (q11EdgeS002G033082P03LogP0 * (q11EdgeS002G033082P03LogY ^ 2)) = q11EdgeS002G033082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P03LogY ^ 2) 0 q11EdgeS002G033082P03LogP0 q11EdgeS002G033082P03LogP1 q11EdgeS002G033082P03LogP0_exact hBridge19
theorem q11EdgeS002G033082P03LogP2_exact : (q11EdgeS002G033082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P03LogP2 := by
  have hBridge1 : q11EdgeS002G033082P03LogP2 = N3.frac (11959504250448001696939243110755211352050625) (58095863402869226546151463217614662181888297921) := rfl
  have hBridge2 : q11EdgeS002G033082P03LogP1 = N3.frac (3458251617573250221025) (241030834962809740805089) := rfl
  have hBridge3 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hInt4 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58806901105 : Int) * (-58806901105 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 490948912783 * 490948912783 := rfl
  have hBridge8 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P03LogY ^ 2) = (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) := pow_two q11EdgeS002G033082P03LogY
  have hBridge10 : (q11EdgeS002G033082P03LogY ^ 2) = N3.frac (3458251617573250221025) (241030834962809740805089) := hBridge9.trans hBridge8
  have hInt11 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58095863402869226546151463217614662181888297921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3458251617573250221025 : Int) * (3458251617573250221025 : Int) * (58095863402869226546151463217614662181888297921 : Int) = (11959504250448001696939243110755211352050625 : Int) * 241030834962809740805089 * 241030834962809740805089 := rfl
  have hBridge15 : (q11EdgeS002G033082P03LogP1 * (q11EdgeS002G033082P03LogY ^ 2)) = N3.frac (11959504250448001696939243110755211352050625) (58095863402869226546151463217614662181888297921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58095863402869226546151463217614662181888297921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58095863402869226546151463217614662181888297921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11959504250448001696939243110755211352050625 : Int) * 58095863402869226546151463217614662181888297921 = (11959504250448001696939243110755211352050625 : Int) * 58095863402869226546151463217614662181888297921 := rfl
  have hBridge19 : (q11EdgeS002G033082P03LogP1 * (q11EdgeS002G033082P03LogY ^ 2)) = q11EdgeS002G033082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P03LogY ^ 2) 1 q11EdgeS002G033082P03LogP1 q11EdgeS002G033082P03LogP2 q11EdgeS002G033082P03LogP1_exact hBridge19
theorem q11EdgeS002G033082P03LogP3_exact : (q11EdgeS002G033082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P03LogP3 := by
  have hBridge1 : q11EdgeS002G033082P03LogP3 = N3.frac (41358974919485963297777625366565315928642463634344234868239390625) (14002894463878910852118202505715756548314467828676971705714818424919969) := rfl
  have hBridge2 : q11EdgeS002G033082P03LogP2 = N3.frac (11959504250448001696939243110755211352050625) (58095863402869226546151463217614662181888297921) := rfl
  have hBridge3 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hInt4 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58806901105 : Int) * (-58806901105 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 490948912783 * 490948912783 := rfl
  have hBridge8 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P03LogY ^ 2) = (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) := pow_two q11EdgeS002G033082P03LogY
  have hBridge10 : (q11EdgeS002G033082P03LogY ^ 2) = N3.frac (3458251617573250221025) (241030834962809740805089) := hBridge9.trans hBridge8
  have hInt11 : (58095863402869226546151463217614662181888297921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14002894463878910852118202505715756548314467828676971705714818424919969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11959504250448001696939243110755211352050625 : Int) * (3458251617573250221025 : Int) * (14002894463878910852118202505715756548314467828676971705714818424919969 : Int) = (41358974919485963297777625366565315928642463634344234868239390625 : Int) * 58095863402869226546151463217614662181888297921 * 241030834962809740805089 := rfl
  have hBridge15 : (q11EdgeS002G033082P03LogP2 * (q11EdgeS002G033082P03LogY ^ 2)) = N3.frac (41358974919485963297777625366565315928642463634344234868239390625) (14002894463878910852118202505715756548314467828676971705714818424919969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14002894463878910852118202505715756548314467828676971705714818424919969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14002894463878910852118202505715756548314467828676971705714818424919969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41358974919485963297777625366565315928642463634344234868239390625 : Int) * 14002894463878910852118202505715756548314467828676971705714818424919969 = (41358974919485963297777625366565315928642463634344234868239390625 : Int) * 14002894463878910852118202505715756548314467828676971705714818424919969 := rfl
  have hBridge19 : (q11EdgeS002G033082P03LogP2 * (q11EdgeS002G033082P03LogY ^ 2)) = q11EdgeS002G033082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P03LogY ^ 2) 2 q11EdgeS002G033082P03LogP2 q11EdgeS002G033082P03LogP3 q11EdgeS002G033082P03LogP2_exact hBridge19
theorem q11EdgeS002G033082P03LogP4_exact : (q11EdgeS002G033082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P03LogP4 := by
  have hBridge1 : q11EdgeS002G033082P03LogP4 = N3.frac (143029741916483818897304885470180783179026870479527892374305011991153633053392562890625) (3375129344524839946985970866574472030597725088322322538915631512805381826750788324598452922241) := rfl
  have hBridge2 : q11EdgeS002G033082P03LogP3 = N3.frac (41358974919485963297777625366565315928642463634344234868239390625) (14002894463878910852118202505715756548314467828676971705714818424919969) := rfl
  have hBridge3 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hInt4 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58806901105 : Int) * (-58806901105 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 490948912783 * 490948912783 := rfl
  have hBridge8 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P03LogY ^ 2) = (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) := pow_two q11EdgeS002G033082P03LogY
  have hBridge10 : (q11EdgeS002G033082P03LogY ^ 2) = N3.frac (3458251617573250221025) (241030834962809740805089) := hBridge9.trans hBridge8
  have hInt11 : (14002894463878910852118202505715756548314467828676971705714818424919969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3375129344524839946985970866574472030597725088322322538915631512805381826750788324598452922241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41358974919485963297777625366565315928642463634344234868239390625 : Int) * (3458251617573250221025 : Int) * (3375129344524839946985970866574472030597725088322322538915631512805381826750788324598452922241 : Int) = (143029741916483818897304885470180783179026870479527892374305011991153633053392562890625 : Int) * 14002894463878910852118202505715756548314467828676971705714818424919969 * 241030834962809740805089 := rfl
  have hBridge15 : (q11EdgeS002G033082P03LogP3 * (q11EdgeS002G033082P03LogY ^ 2)) = N3.frac (143029741916483818897304885470180783179026870479527892374305011991153633053392562890625) (3375129344524839946985970866574472030597725088322322538915631512805381826750788324598452922241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3375129344524839946985970866574472030597725088322322538915631512805381826750788324598452922241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3375129344524839946985970866574472030597725088322322538915631512805381826750788324598452922241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143029741916483818897304885470180783179026870479527892374305011991153633053392562890625 : Int) * 3375129344524839946985970866574472030597725088322322538915631512805381826750788324598452922241 = (143029741916483818897304885470180783179026870479527892374305011991153633053392562890625 : Int) * 3375129344524839946985970866574472030597725088322322538915631512805381826750788324598452922241 := rfl
  have hBridge19 : (q11EdgeS002G033082P03LogP3 * (q11EdgeS002G033082P03LogY ^ 2)) = q11EdgeS002G033082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P03LogY ^ 2) 3 q11EdgeS002G033082P03LogP3 q11EdgeS002G033082P03LogP4 q11EdgeS002G033082P03LogP3_exact hBridge19
theorem q11EdgeS002G033082P03LogP5_exact : (q11EdgeS002G033082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P03LogP5 := by
  have hBridge1 : q11EdgeS002G033082P03LogP5 = N3.frac (494632836343764676822712833392968596083789520326361654846845689010834201357013573444867132693766994150390625) (813510244018302915524155426023482978417773601957695911892816412689992250703189226263051424076122862921741292054084449) := rfl
  have hBridge2 : q11EdgeS002G033082P03LogP4 = N3.frac (143029741916483818897304885470180783179026870479527892374305011991153633053392562890625) (3375129344524839946985970866574472030597725088322322538915631512805381826750788324598452922241) := rfl
  have hBridge3 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hInt4 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58806901105 : Int) * (-58806901105 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 490948912783 * 490948912783 := rfl
  have hBridge8 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P03LogY ^ 2) = (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) := pow_two q11EdgeS002G033082P03LogY
  have hBridge10 : (q11EdgeS002G033082P03LogY ^ 2) = N3.frac (3458251617573250221025) (241030834962809740805089) := hBridge9.trans hBridge8
  have hInt11 : (3375129344524839946985970866574472030597725088322322538915631512805381826750788324598452922241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (813510244018302915524155426023482978417773601957695911892816412689992250703189226263051424076122862921741292054084449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143029741916483818897304885470180783179026870479527892374305011991153633053392562890625 : Int) * (3458251617573250221025 : Int) * (813510244018302915524155426023482978417773601957695911892816412689992250703189226263051424076122862921741292054084449 : Int) = (494632836343764676822712833392968596083789520326361654846845689010834201357013573444867132693766994150390625 : Int) * 3375129344524839946985970866574472030597725088322322538915631512805381826750788324598452922241 * 241030834962809740805089 := rfl
  have hBridge15 : (q11EdgeS002G033082P03LogP4 * (q11EdgeS002G033082P03LogY ^ 2)) = N3.frac (494632836343764676822712833392968596083789520326361654846845689010834201357013573444867132693766994150390625) (813510244018302915524155426023482978417773601957695911892816412689992250703189226263051424076122862921741292054084449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (813510244018302915524155426023482978417773601957695911892816412689992250703189226263051424076122862921741292054084449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (813510244018302915524155426023482978417773601957695911892816412689992250703189226263051424076122862921741292054084449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (494632836343764676822712833392968596083789520326361654846845689010834201357013573444867132693766994150390625 : Int) * 813510244018302915524155426023482978417773601957695911892816412689992250703189226263051424076122862921741292054084449 = (494632836343764676822712833392968596083789520326361654846845689010834201357013573444867132693766994150390625 : Int) * 813510244018302915524155426023482978417773601957695911892816412689992250703189226263051424076122862921741292054084449 := rfl
  have hBridge19 : (q11EdgeS002G033082P03LogP4 * (q11EdgeS002G033082P03LogY ^ 2)) = q11EdgeS002G033082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P03LogY ^ 2) 4 q11EdgeS002G033082P03LogP4 q11EdgeS002G033082P03LogP5 q11EdgeS002G033082P03LogP4_exact hBridge19
theorem q11EdgeS002G033082P03LogP6_exact : (q11EdgeS002G033082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P03LogP6 := by
  have hBridge1 : q11EdgeS002G033082P03LogP6 = N3.frac (1710564806390668944249914832277093070319608224542210852547565540146235561111324904204197407899568427810277853124451932871337890625) (196081053366530650178965663663570931278525619829709579053055681914661937820186598043723595365465197340750382171792601185559355358264054960961) := rfl
  have hBridge2 : q11EdgeS002G033082P03LogP5 = N3.frac (494632836343764676822712833392968596083789520326361654846845689010834201357013573444867132693766994150390625) (813510244018302915524155426023482978417773601957695911892816412689992250703189226263051424076122862921741292054084449) := rfl
  have hBridge3 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hInt4 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58806901105 : Int) * (-58806901105 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 490948912783 * 490948912783 := rfl
  have hBridge8 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P03LogY ^ 2) = (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) := pow_two q11EdgeS002G033082P03LogY
  have hBridge10 : (q11EdgeS002G033082P03LogY ^ 2) = N3.frac (3458251617573250221025) (241030834962809740805089) := hBridge9.trans hBridge8
  have hInt11 : (813510244018302915524155426023482978417773601957695911892816412689992250703189226263051424076122862921741292054084449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (196081053366530650178965663663570931278525619829709579053055681914661937820186598043723595365465197340750382171792601185559355358264054960961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (494632836343764676822712833392968596083789520326361654846845689010834201357013573444867132693766994150390625 : Int) * (3458251617573250221025 : Int) * (196081053366530650178965663663570931278525619829709579053055681914661937820186598043723595365465197340750382171792601185559355358264054960961 : Int) = (1710564806390668944249914832277093070319608224542210852547565540146235561111324904204197407899568427810277853124451932871337890625 : Int) * 813510244018302915524155426023482978417773601957695911892816412689992250703189226263051424076122862921741292054084449 * 241030834962809740805089 := rfl
  have hBridge15 : (q11EdgeS002G033082P03LogP5 * (q11EdgeS002G033082P03LogY ^ 2)) = N3.frac (1710564806390668944249914832277093070319608224542210852547565540146235561111324904204197407899568427810277853124451932871337890625) (196081053366530650178965663663570931278525619829709579053055681914661937820186598043723595365465197340750382171792601185559355358264054960961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (196081053366530650178965663663570931278525619829709579053055681914661937820186598043723595365465197340750382171792601185559355358264054960961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (196081053366530650178965663663570931278525619829709579053055681914661937820186598043723595365465197340750382171792601185559355358264054960961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1710564806390668944249914832277093070319608224542210852547565540146235561111324904204197407899568427810277853124451932871337890625 : Int) * 196081053366530650178965663663570931278525619829709579053055681914661937820186598043723595365465197340750382171792601185559355358264054960961 = (1710564806390668944249914832277093070319608224542210852547565540146235561111324904204197407899568427810277853124451932871337890625 : Int) * 196081053366530650178965663663570931278525619829709579053055681914661937820186598043723595365465197340750382171792601185559355358264054960961 := rfl
  have hBridge19 : (q11EdgeS002G033082P03LogP5 * (q11EdgeS002G033082P03LogY ^ 2)) = q11EdgeS002G033082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P03LogY ^ 2) 5 q11EdgeS002G033082P03LogP5 q11EdgeS002G033082P03LogP6 q11EdgeS002G033082P03LogP5_exact hBridge19
def q11EdgeS002G033082P03LogPositive : QI := ⟨((1259572396577 : Rat) / 1099511627776), ((157446549573 : Rat) / 137438953472)⟩
theorem q11EdgeS002G033082P03LogPositive_exact : logPos q11EdgeS002G033082P03LogArgument q11EdgeS002G033082P03LogK = q11EdgeS002G033082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082P03LogArgument q11EdgeS002G033082P03LogK q11EdgeS002G033082P03LogDown q11EdgeS002G033082P03LogUp q11EdgeS002G033082P03LogY q11EdgeS002G033082P03LogH0 q11EdgeS002G033082P03LogP6 q11EdgeS002G033082P03LogPositive
    q11EdgeS002G033082P03LogDown_exact q11EdgeS002G033082P03LogUp_exact q11EdgeS002G033082P03LogY_exact q11EdgeS002G033082P03LogH0_exact q11EdgeS002G033082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P03LogDown = N3.frac (216071005839) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G033082P03LogUp = N3.frac (864284023357) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082P03LogY = N3.frac (-58806901105) (490948912783) := rfl
  have hBridge7 : q11EdgeS002G033082P03LogH0 = N3.frac (80926041918718438083714147324952678794626450273170636353934534008926704115211459923725741267177101827341025108007914276) (80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451) := rfl
  have hBridge8 : q11EdgeS002G033082P03LogP6 = N3.frac (1710564806390668944249914832277093070319608224542210852547565540146235561111324904204197407899568427810277853124451932871337890625) (196081053366530650178965663663570931278525619829709579053055681914661937820186598043723595365465197340750382171792601185559355358264054960961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (216071005839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216071005838 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (490948912783 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490948912782 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-58806901105 : Int) * 1 < (0 : Int) * 490948912783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58806901104 rfl
  have hBridge16 : q11EdgeS002G033082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G033082P03LogY) = N3.frac (58806901105) (490948912783) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-58806901105) (490948912783))
  have hInt18 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39539805014023265707404976699073376174830147741012292222046695766359024050835165868591844574805046588354464784567893270030743545133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-58806901105 : Int) * (80926041918718438083714147324952678794626450273170636353934534008926704115211459923725741267177101827341025108007914276 : Int) * (39539805014023265707404976699073376174830147741012292222046695766359024050835165868591844574805046588354464784567893270030743545133 : Int) = (-4759009743933159636729043572827892480680428266631545846855745919107211876096836849897210509841701209680958448635943358386049674980 : Int) * 490948912783 * 80537514157811988636891387176324814863359586593811895277388824856309232819615733400042090983536163429252387913354360451 := rfl
  have hBridge22 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogH0) = N3.frac (-4759009743933159636729043572827892480680428266631545846855745919107211876096836849897210509841701209680958448635943358386049674980) (39539805014023265707404976699073376174830147741012292222046695766359024050835165868591844574805046588354464784567893270030743545133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39539805014023265707404976699073376174830147741012292222046695766359024050835165868591844574805046588354464784567893270030743545133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39539805014023265707404976699073376174830147741012292222046695766359024050835165868591844574805046588354464784567893270030743545133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4759009743933159636729043572827892480680428266631545846855745919107211876096836849897210509841701209680958448635943358386049674980 : Int) * (39539805014023265707404976699073376174830147741012292222046695766359024050835165868591844574805046588354464784567893270030743545133 : Int) = (-9518019487866319273458087145655784961360856533263091693711491838214423752193673699794421019683402419361916897271886716772099349960 : Int) * 1 * 39539805014023265707404976699073376174830147741012292222046695766359024050835165868591844574805046588354464784567893270030743545133 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogH0)) = N3.frac (-9518019487866319273458087145655784961360856533263091693711491838214423752193673699794421019683402419361916897271886716772099349960) (39539805014023265707404976699073376174830147741012292222046695766359024050835165868591844574805046588354464784567893270030743545133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (196081053366530650178965663663570931278525619829709579053055681914661937820186598043723595365465197340750382171792601185559355358264054960961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96265779967643624706009296951118197394594961210607103438738277709963954159812559259753533841638956179465942908633323882213882352854083237312760458864463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58806901105 : Int) * (1710564806390668944249914832277093070319608224542210852547565540146235561111324904204197407899568427810277853124451932871337890625 : Int) * (96265779967643624706009296951118197394594961210607103438738277709963954159812559259753533841638956179465942908633323882213882352854083237312760458864463 : Int) = (100593015403109540599299499946391674143166011602998427503822424027885581880307867537059835692247266306419341411261360073690866023023681640625 : Int) * 490948912783 * 196081053366530650178965663663570931278525619829709579053055681914661937820186598043723595365465197340750382171792601185559355358264054960961 := rfl
  have hBridge32 : ((-q11EdgeS002G033082P03LogY) * q11EdgeS002G033082P03LogP6) = N3.frac (100593015403109540599299499946391674143166011602998427503822424027885581880307867537059835692247266306419341411261360073690866023023681640625) (96265779967643624706009296951118197394594961210607103438738277709963954159812559259753533841638956179465942908633323882213882352854083237312760458864463) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (490948912783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-58806901105 : Int) * (-58806901105 : Int) * (241030834962809740805089 : Int) = (3458251617573250221025 : Int) * 490948912783 * 490948912783 := rfl
  have hBridge37 : (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) = N3.frac (3458251617573250221025) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G033082P03LogY ^ 2) = (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogY) := pow_two q11EdgeS002G033082P03LogY
  have hBridge39 : (q11EdgeS002G033082P03LogY ^ 2) = N3.frac (3458251617573250221025) (241030834962809740805089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 241030834962809740805089 - (3458251617573250221025 : Int) * 1) * (241030834962809740805089 : Int) = (237572583345236490584064 : Int) * 1 * 241030834962809740805089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G033082P03LogY ^ 2)) = N3.frac (237572583345236490584064) (241030834962809740805089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (96265779967643624706009296951118197394594961210607103438738277709963954159812559259753533841638956179465942908633323882213882352854083237312760458864463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (241030834962809740805089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (94884582041903454319425174225515368794290068069893780125322740238680637939082469917711458026650622433688603501426646178414222147492141384021310112268288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (237572583345236490584064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (100593015403109540599299499946391674143166011602998427503822424027885581880307867537059835692247266306419341411261360073690866023023681640625 : Int) * 241030834962809740805089 * (94884582041903454319425174225515368794290068069893780125322740238680637939082469917711458026650622433688603501426646178414222147492141384021310112268288 : Int) = (100593015403109540599299499946391674143166011602998427503822424027885581880307867537059835692247266306419341411261360073690866023023681640625 : Int) * 96265779967643624706009296951118197394594961210607103438738277709963954159812559259753533841638956179465942908633323882213882352854083237312760458864463 * (237572583345236490584064 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G033082P03LogY) * q11EdgeS002G033082P03LogP6) / ((1 : Rat) - (q11EdgeS002G033082P03LogY ^ 2))) = N3.frac (100593015403109540599299499946391674143166011602998427503822424027885581880307867537059835692247266306419341411261360073690866023023681640625) (94884582041903454319425174225515368794290068069893780125322740238680637939082469917711458026650622433688603501426646178414222147492141384021310112268288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (94884582041903454319425174225515368794290068069893780125322740238680637939082469917711458026650622433688603501426646178414222147492141384021310112268288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (47442291020951727159712587112757684397145034034946890062661370119340318969541234958855729013325311216844301750713323089207111073746070692010655056134144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (100593015403109540599299499946391674143166011602998427503822424027885581880307867537059835692247266306419341411261360073690866023023681640625 : Int) * (47442291020951727159712587112757684397145034034946890062661370119340318969541234958855729013325311216844301750713323089207111073746070692010655056134144 : Int) = (100593015403109540599299499946391674143166011602998427503822424027885581880307867537059835692247266306419341411261360073690866023023681640625 : Int) * 1 * 94884582041903454319425174225515368794290068069893780125322740238680637939082469917711458026650622433688603501426646178414222147492141384021310112268288 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G033082P03LogY) * q11EdgeS002G033082P03LogP6) / ((1 : Rat) - (q11EdgeS002G033082P03LogY ^ 2)))) = N3.frac (100593015403109540599299499946391674143166011602998427503822424027885581880307867537059835692247266306419341411261360073690866023023681640625) (47442291020951727159712587112757684397145034034946890062661370119340318969541234958855729013325311216844301750713323089207111073746070692010655056134144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G033082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G033082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G033082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G033082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((864284023357 : Int) * 274877906944 - (216071005839 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G033082P03LogUp - q11EdgeS002G033082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (864284023356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (216071005839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (864284023356 : Int) = (1 : Int) * 1099511627776 * (216071005839 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G033082P03LogUp - q11EdgeS002G033082P03LogDown) / q11EdgeS002G033082P03LogDown) = N3.frac (1) (864284023356) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (39539805014023265707404976699073376174830147741012292222046695766359024050835165868591844574805046588354464784567893270030743545133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (47442291020951727159712587112757684397145034034946890062661370119340318969541234958855729013325311216844301750713323089207111073746070692010655056134144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9518019487866319273458087145655784961360856533263091693711491838214423752193673699794421019683402419361916897271886716772099349960 : Int) * 47442291020951727159712587112757684397145034034946890062661370119340318969541234958855729013325311216844301750713323089207111073746070692010655056134144 - (100593015403109540599299499946391674143166011602998427503822424027885581880307867537059835692247266306419341411261360073690866023023681640625 : Int) * 39539805014023265707404976699073376174830147741012292222046695766359024050835165868591844574805046588354464784567893270030743545133) * (1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752 : Int) = (-376870079680437281808272497303396238594297598679232183857977165760443416751238102484411838521933845446295374800546965022400365110239981834801694016646865 : Int) * 39539805014023265707404976699073376174830147741012292222046695766359024050835165868591844574805046588354464784567893270030743545133 * 47442291020951727159712587112757684397145034034946890062661370119340318969541234958855729013325311216844301750713323089207111073746070692010655056134144 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P03LogY) * q11EdgeS002G033082P03LogP6) / ((1 : Rat) - (q11EdgeS002G033082P03LogY ^ 2))))) = N3.frac (-376870079680437281808272497303396238594297598679232183857977165760443416751238102484411838521933845446295374800546965022400365110239981834801694016646865) (1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G033082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (746534158559516428122766196594716827919858037544845281633293730706324828145437599965209511489741931035929659735460120174329121319589773576904114176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-376870079680437281808272497303396238594297598679232183857977165760443416751238102484411838521933845446295374800546965022400365110239981834801694016646865 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752) * (746534158559516428122766196594716827919858037544845281633293730706324828145437599965209511489741931035929659735460120174329121319589773576904114176000000000000000000000 : Int) = (855210436587834952854081915277081583996796518438354239719681930880374896465828025475744036425854643316937628534056494279066265677356244459626092382364347581100167537659 : Int) * 1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P03LogY) * q11EdgeS002G033082P03LogP6) / ((1 : Rat) - (q11EdgeS002G033082P03LogY ^ 2))))) + ((q11EdgeS002G033082P03LogK : Rat) * L2.lo)) = N3.frac (855210436587834952854081915277081583996796518438354239719681930880374896465828025475744036425854643316937628534056494279066265677356244459626092382364347581100167537659) (746534158559516428122766196594716827919858037544845281633293730706324828145437599965209511489741931035929659735460120174329121319589773576904114176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (39539805014023265707404976699073376174830147741012292222046695766359024050835165868591844574805046588354464784567893270030743545133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (47442291020951727159712587112757684397145034034946890062661370119340318969541234958855729013325311216844301750713323089207111073746070692010655056134144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9518019487866319273458087145655784961360856533263091693711491838214423752193673699794421019683402419361916897271886716772099349960 : Int) * 47442291020951727159712587112757684397145034034946890062661370119340318969541234958855729013325311216844301750713323089207111073746070692010655056134144 + (100593015403109540599299499946391674143166011602998427503822424027885581880307867537059835692247266306419341411261360073690866023023681640625 : Int) * 39539805014023265707404976699073376174830147741012292222046695766359024050835165868591844574805046588354464784567893270030743545133) * (1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752 : Int) = (-376870079673798142791667267623842471597835748185783227092179269545191136765397654080311519264487896290607055224323288489257115345376384677282131028365615 : Int) * 39539805014023265707404976699073376174830147741012292222046695766359024050835165868591844574805046588354464784567893270030743545133 * 47442291020951727159712587112757684397145034034946890062661370119340318969541234958855729013325311216844301750713323089207111073746070692010655056134144 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P03LogY) * q11EdgeS002G033082P03LogP6) / ((1 : Rat) - (q11EdgeS002G033082P03LogY ^ 2))))) = N3.frac (-376870079673798142791667267623842471597835748185783227092179269545191136765397654080311519264487896290607055224323288489257115345376384677282131028365615) (1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (864284023356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-376870079673798142791667267623842471597835748185783227092179269545191136765397654080311519264487896290607055224323288489257115345376384677282131028365615 : Int) * 864284023356 + (1 : Int) * 1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752) * (1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752 : Int) = (-376870079671986706317795835649480629678367351554581082421219311432895822328049668317188164822969630626381959750480741281733885616454778912579098122015023 : Int) * 1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752 * 864284023356 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P03LogY) * q11EdgeS002G033082P03LogP6) / ((1 : Rat) - (q11EdgeS002G033082P03LogY ^ 2))))) + ((q11EdgeS002G033082P03LogUp - q11EdgeS002G033082P03LogDown) / q11EdgeS002G033082P03LogDown)) = N3.frac (-376870079671986706317795835649480629678367351554581082421219311432895822328049668317188164822969630626381959750480741281733885616454778912579098122015023) (1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G033082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (746534158559516428122766196594716827919858037544845281633293730706324828145437599965209511489741931035929659735460120174329121319589773576904114176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-376870079671986706317795835649480629678367351554581082421219311432895822328049668317188164822969630626381959750480741281733885616454778912579098122015023 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752) * (746534158559516428122766196594716827919858037544845281633293730706324828145437599965209511489741931035929659735460120174329121319589773576904114176000000000000000000000 : Int) = (855210436591864501257634854149084387278805298857748307773389733926531822223867540301135870089296270975399148330878896413474359801831858171035787638358706914936104672261 : Int) * 1565595603691406996270515374721003585105786123153247372067825213938230525994860753642239057439735270155861957773539661943834665433620332836351616852426752 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P03LogY) * q11EdgeS002G033082P03LogP6) / ((1 : Rat) - (q11EdgeS002G033082P03LogY ^ 2))))) + ((q11EdgeS002G033082P03LogUp - q11EdgeS002G033082P03LogDown) / q11EdgeS002G033082P03LogDown)) + ((q11EdgeS002G033082P03LogK : Rat) * L2.hi)) = N3.frac (855210436591864501257634854149084387278805298857748307773389733926531822223867540301135870089296270975399148330878896413474359801831858171035787638358706914936104672261) (746534158559516428122766196594716827919858037544845281633293730706324828145437599965209511489741931035929659735460120174329121319589773576904114176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (746534158559516428122766196594716827919858037544845281633293730706324828145437599965209511489741931035929659735460120174329121319589773576904114176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1259572396577 : Int) * 746534158559516428122766196594716827919858037544845281633293730706324828145437599965209511489741931035929659735460120174329121319589773576904114176000000000000000000000 ≤ (855210436587834952854081915277081583996796518438354239719681930880374896465828025475744036425854643316937628534056494279066265677356244459626092382364347581100167537659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 309810751424444252897083167383317917627651125180088507300904387283541753929366086266414379200194012756037279332023002601367727279761638860018028851693382237760870416384 rfl
  have hInt115 : (855210436587834952854081915277081583996796518438354239719681930880374896465828025475744036425854643316937628534056494279066265677356244459626092382364347581100167537659 : Int) * 1099511627776 < ((1259572396577 : Int)+1) * 746534158559516428122766196594716827919858037544845281633293730706324828145437599965209511489741931035929659735460120174329121319589773576904114176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436723407135072175225683029211398910292206912364756774332389343422783074216071513698795132289547918279892380403437117572961394039828134716886085324306617762239129583615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P03LogY) * q11EdgeS002G033082P03LogP6) / ((1 : Rat) - (q11EdgeS002G033082P03LogY ^ 2))))) + ((q11EdgeS002G033082P03LogK : Rat) * L2.lo))) = N3.frac (1259572396577) 1099511627776 := root129_rdn_cert (1259572396577 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (746534158559516428122766196594716827919858037544845281633293730706324828145437599965209511489741931035929659735460120174329121319589773576904114176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1259572396584 : Int)-1) * 746534158559516428122766196594716827919858037544845281633293730706324828145437599965209511489741931035929659735460120174329121319589773576904114176000000000000000000000 < (855210436591864501257634854149084387278805298857748307773389733926531822223867540301135870089296270975399148330878896413474359801831858171035787638358706914936104672261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261141124460019645104913537651606284161030625241803537053954704403602449252599934783294679375671438203507484104762590627396593610881731945056396415903615230411104321535 rfl
  have hInt119 : (855210436591864501257634854149084387278805298857748307773389733926531822223867540301135870089296270975399148330878896413474359801831858171035787638358706914936104672261 : Int) * 1099511627776 ≤ (1259572396584 : Int) * 746534158559516428122766196594716827919858037544845281633293730706324828145437599965209511489741931035929659735460120174329121319589773576904114176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485393034099496783017852658943110543758827412303041744579339026302722378892837665181914832114070492832422175630697529546932527708708041631847717760096384769588895678464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P03LogY) * q11EdgeS002G033082P03LogP6) / ((1 : Rat) - (q11EdgeS002G033082P03LogY ^ 2))))) + ((q11EdgeS002G033082P03LogUp - q11EdgeS002G033082P03LogDown) / q11EdgeS002G033082P03LogDown)) + ((q11EdgeS002G033082P03LogK : Rat) * L2.hi))) = N3.frac (1259572396584) 1099511627776 := root129_rup_cert (1259572396584 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G033082P03LogPositive.lo = N3.frac (1259572396577) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G033082P03LogPositive.hi = N3.frac (157446549573) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1259572396577 : Int) * 1099511627776 = (1259572396577 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P03LogY) * q11EdgeS002G033082P03LogP6) / ((1 : Rat) - (q11EdgeS002G033082P03LogY ^ 2))))) + ((q11EdgeS002G033082P03LogK : Rat) * L2.lo))) = q11EdgeS002G033082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1259572396584 : Int) * 137438953472 = (157446549573 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G033082P03LogY * q11EdgeS002G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P03LogY) * q11EdgeS002G033082P03LogP6) / ((1 : Rat) - (q11EdgeS002G033082P03LogY ^ 2))))) + ((q11EdgeS002G033082P03LogUp - q11EdgeS002G033082P03LogDown) / q11EdgeS002G033082P03LogDown)) + ((q11EdgeS002G033082P03LogK : Rat) * L2.hi))) = q11EdgeS002G033082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G033082P03LogValue : QI := ⟨((1259572396577 : Rat) / 1099511627776), ((157446549573 : Rat) / 137438953472)⟩
theorem q11EdgeS002G033082P03LogValue_exact : logI q11EdgeS002G033082P03LogArgument = q11EdgeS002G033082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082P03LogArgument q11EdgeS002G033082P03LogK q11EdgeS002G033082P03LogPositive q11EdgeS002G033082P03LogValue q11EdgeS002G033082P03LogK_exact q11EdgeS002G033082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P03LogArgument = N3.frac (1161361887564847968302350753571301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (1161361887564847968302350753571301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1161361887564847968302350753571300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P03LogPositive.lo = N3.frac (1259572396577) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G033082P03LogPositive.hi = N3.frac (157446549573) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G033082P03LogValue.lo = N3.frac (1259572396577) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G033082P03LogValue.hi = N3.frac (157446549573) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1259572396577 : Int) * 1099511627776 = (1259572396577 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G033082P03LogPositive.lo = q11EdgeS002G033082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157446549573 : Int) * 137438953472 = (157446549573 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G033082P03LogPositive.hi = q11EdgeS002G033082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082P03AtanMagnitude : Rat := ((11288296360847717 : Rat) / 1270659277343750)
def q11EdgeS002G033082P03AtanReduced : Rat := ((1270659277343750 : Rat) / 11288296360847717)
def q11EdgeS002G033082P03AtanRatio : Rat := ((1270659277343750 : Rat) / 11288296360847717)
def q11EdgeS002G033082P03AtanDown : Rat := ((123765766393 : Rat) / 1099511627776)
def q11EdgeS002G033082P03AtanUp : Rat := ((61882883197 : Rat) / 549755813888)
def q11EdgeS002G033082P03AtanIndex : Nat := 0
theorem q11EdgeS002G033082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082P03AtanArgument = q11EdgeS002G033082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082P03AtanArgument = N3.frac (11288296360847717) (1270659277343750) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt5 : (0 : Int) * 1270659277343750 ≤ (11288296360847717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11288296360847717 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082P03AtanMagnitude = N3.frac (11288296360847717) (1270659277343750) := rfl
  have hInt8 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11288296360847717 : Int) * 1270659277343750 = (11288296360847717 : Int) * 1270659277343750 := rfl
  have hBridge11 : q11EdgeS002G033082P03AtanArgument = q11EdgeS002G033082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082P03AtanMagnitude = q11EdgeS002G033082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G033082P03AtanMagnitude = N3.frac (11288296360847717) (1270659277343750) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt5 : (1 : Int) * 1270659277343750 < (11288296360847717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10017637083503966 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11288296360847717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11288296360847717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1270659277343750 * (11288296360847717 : Int) = (1270659277343750 : Int) * 1 * (11288296360847717 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082P03AtanMagnitude) = N3.frac (1270659277343750) (11288296360847717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082P03AtanReduced = N3.frac (1270659277343750) (11288296360847717) := rfl
  have hInt14 : (11288296360847717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11288296360847717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1270659277343750 : Int) * 11288296360847717 = (1270659277343750 : Int) * 11288296360847717 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082P03AtanMagnitude) = q11EdgeS002G033082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082P03AtanIndex_exact : atIdx q11EdgeS002G033082P03AtanReduced = q11EdgeS002G033082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G033082P03AtanReduced = N3.frac (1270659277343750) (11288296360847717) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11288296360847717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11288296360847716 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1270659277343750 : Int) * 8 < (1 : Int) * 11288296360847717 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123022142097716 rfl
  have hBridge13 : q11EdgeS002G033082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G033082P03AtanIndex]
theorem q11EdgeS002G033082P03AtanRatio_exact : (q11EdgeS002G033082P03AtanReduced - (q11EdgeS002G033082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082P03AtanReduced * ((q11EdgeS002G033082P03AtanIndex : Rat) / 4)) = q11EdgeS002G033082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G033082P03AtanReduced = N3.frac (1270659277343750) (11288296360847717) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G033082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G033082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G033082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11288296360847717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11288296360847717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1270659277343750 : Int) * 1 - (0 : Int) * 11288296360847717) * (11288296360847717 : Int) = (1270659277343750 : Int) * 11288296360847717 * 1 := rfl
  have hBridge16 : (q11EdgeS002G033082P03AtanReduced - ((q11EdgeS002G033082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1270659277343750) (11288296360847717) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11288296360847717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1270659277343750 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11288296360847717 * 1 := rfl
  have hBridge22 : (q11EdgeS002G033082P03AtanReduced * ((q11EdgeS002G033082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082P03AtanReduced * ((q11EdgeS002G033082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11288296360847717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11288296360847717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1270659277343750 : Int) * 1 * (11288296360847717 : Int) = (1270659277343750 : Int) * 11288296360847717 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082P03AtanReduced - ((q11EdgeS002G033082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P03AtanReduced * ((q11EdgeS002G033082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1270659277343750) (11288296360847717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082P03AtanRatio = N3.frac (1270659277343750) (11288296360847717) := rfl
  have hInt35 : (11288296360847717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11288296360847717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1270659277343750 : Int) * 11288296360847717 = (1270659277343750 : Int) * 11288296360847717 := rfl
  have hBridge38 : ((q11EdgeS002G033082P03AtanReduced - ((q11EdgeS002G033082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P03AtanReduced * ((q11EdgeS002G033082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082P03AtanDown_exact : rdn q11EdgeS002G033082P03AtanRatio = q11EdgeS002G033082P03AtanDown := by
  have hBridge1 : q11EdgeS002G033082P03AtanRatio = N3.frac (1270659277343750) (11288296360847717) := rfl
  have hInt2 : 0 < (11288296360847717 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (123765766393 : Int) * 11288296360847717 ≤ (1270659277343750 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9271826330625219 rfl
  have hInt4 : (1270659277343750 : Int) * 1099511627776 < ((123765766393 : Int)+1) * 11288296360847717 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2016470030222497 rfl
  have hBridge5 : (rdn q11EdgeS002G033082P03AtanRatio) = N3.frac (123765766393) 1099511627776 := root129_rdn_cert (123765766393 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123765766393 : Int) * 1099511627776 = (123765766393 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082P03AtanRatio) = q11EdgeS002G033082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082P03AtanUp_exact : rup q11EdgeS002G033082P03AtanRatio = q11EdgeS002G033082P03AtanUp := by
  have hBridge1 : q11EdgeS002G033082P03AtanRatio = N3.frac (1270659277343750) (11288296360847717) := rfl
  have hInt2 : 0 < (11288296360847717 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((123765766394 : Int)-1) * 11288296360847717 < (1270659277343750 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9271826330625218 rfl
  have hInt4 : (1270659277343750 : Int) * 1099511627776 ≤ (123765766394 : Int) * 11288296360847717 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2016470030222498 rfl
  have hBridge5 : (rup q11EdgeS002G033082P03AtanRatio) = N3.frac (123765766394) 1099511627776 := root129_rup_cert (123765766394 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P03AtanUp = N3.frac (61882883197) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123765766394 : Int) * 549755813888 = (61882883197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082P03AtanRatio) = q11EdgeS002G033082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082P03AtanH0 : Rat := ((8909990136313376519841330019812474414435515233971674434339598906470485836960780916618624161777521794550654437424647439158133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G033082P03AtanH1 : Rat := ((2448477420276268006918506269043567048751513823453614808954834104782357785016516845239882278859339643 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G033082P03AtanH2 : Rat := ((1213451414486021528901187751314125478519781547612697264927777809747926680213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G033082P03AtanH3 : Rat := ((143277536604104017045724287961306593003733808892639 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G033082P03AtanH4 : Rat := ((13160322331383301087693895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G033082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P03AtanP1 : Rat := ((15317964930846648230449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G033082P03AtanP2 : Rat := ((234640049622647760704845493533262423010741601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G033082P03AtanP3 : Rat := ((3594208051491835715025335627805845418245253560574043405405839208849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G033082P03AtanP4 : Rat := ((55055952886918603550740676190906292016166109683726605778057747900195699352433827992043201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G033082P03AtanP5 : Rat := ((843345155556164450042212302113321327700287979030924632281195519683872473909239921645308187633771548978611627249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G033082P03AtanP6 : Rat := ((12918331517408738374668708335448301292471470898863858966830737626759843450852614700637816618307559860569534172705077645129182239904801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G033082P03AtanH6_exact : hsum (-q11EdgeS002G033082P03AtanDown ^ 2) 6 0 = q11EdgeS002G033082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123765766393 : Int) * (123765766393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15317964930846648230449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03AtanDown ^ 2) = (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) := pow_two q11EdgeS002G033082P03AtanDown
  have hBridge8 : (q11EdgeS002G033082P03AtanDown ^ 2) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P03AtanDown ^ 2)) = N3.frac (-15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082P03AtanH5_exact : hsum (-q11EdgeS002G033082P03AtanDown ^ 2) 5 1 = q11EdgeS002G033082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123765766393 : Int) * (123765766393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15317964930846648230449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03AtanDown ^ 2) = (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) := pow_two q11EdgeS002G033082P03AtanDown
  have hBridge8 : (q11EdgeS002G033082P03AtanDown ^ 2) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P03AtanDown ^ 2)) = N3.frac (-15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15317964930846648230449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH6)) = q11EdgeS002G033082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P03AtanDown ^ 2) 5 0 q11EdgeS002G033082P03AtanH6 q11EdgeS002G033082P03AtanH5 q11EdgeS002G033082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0a5da284a6ef443d : q11EdgeS002G033082P03AtanH4 = N3.frac (13160322331383301087693895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P03AtanH4_exact : hsum (-q11EdgeS002G033082P03AtanDown ^ 2) 4 2 = q11EdgeS002G033082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123765766393 : Int) * (123765766393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15317964930846648230449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03AtanDown ^ 2) = (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) := pow_two q11EdgeS002G033082P03AtanDown
  have hBridge8 : (q11EdgeS002G033082P03AtanDown ^ 2) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P03AtanDown ^ 2)) = N3.frac (-15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P03AtanH4 = N3.frac (13160322331383301087693895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a5da284a6ef443d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15317964930846648230449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15317964930846648230449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH5) = N3.frac (-15317964930846648230449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15317964930846648230449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13160322331383301087693895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH5)) = N3.frac (13160322331383301087693895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13160322331383301087693895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13160322331383301087693895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH5)) = q11EdgeS002G033082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P03AtanDown ^ 2) 4 1 q11EdgeS002G033082P03AtanH5 q11EdgeS002G033082P03AtanH4 q11EdgeS002G033082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_42df81f44df51ae5 : q11EdgeS002G033082P03AtanH3 = N3.frac (143277536604104017045724287961306593003733808892639) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P03AtanH3_exact : hsum (-q11EdgeS002G033082P03AtanDown ^ 2) 3 3 = q11EdgeS002G033082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123765766393 : Int) * (123765766393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15317964930846648230449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03AtanDown ^ 2) = (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) := pow_two q11EdgeS002G033082P03AtanDown
  have hBridge8 : (q11EdgeS002G033082P03AtanDown ^ 2) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P03AtanDown ^ 2)) = N3.frac (-15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P03AtanH3 = N3.frac (143277536604104017045724287961306593003733808892639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42df81f44df51ae5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P03AtanH4 = N3.frac (13160322331383301087693895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a5da284a6ef443d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15317964930846648230449 : Int) * (13160322331383301087693895 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-201589355950767408062930068229346563171930408855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH4) = N3.frac (-201589355950767408062930068229346563171930408855) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-201589355950767408062930068229346563171930408855 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143277536604104017045724287961306593003733808892639 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH4)) = N3.frac (143277536604104017045724287961306593003733808892639) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143277536604104017045724287961306593003733808892639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143277536604104017045724287961306593003733808892639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH4)) = q11EdgeS002G033082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P03AtanDown ^ 2) 3 2 q11EdgeS002G033082P03AtanH4 q11EdgeS002G033082P03AtanH3 q11EdgeS002G033082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1f2333e3c28af679 : q11EdgeS002G033082P03AtanH2 = N3.frac (1213451414486021528901187751314125478519781547612697264927777809747926680213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P03AtanH2_exact : hsum (-q11EdgeS002G033082P03AtanDown ^ 2) 2 4 = q11EdgeS002G033082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123765766393 : Int) * (123765766393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15317964930846648230449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03AtanDown ^ 2) = (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) := pow_two q11EdgeS002G033082P03AtanDown
  have hBridge8 : (q11EdgeS002G033082P03AtanDown ^ 2) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P03AtanDown ^ 2)) = N3.frac (-15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P03AtanH2 = N3.frac (1213451414486021528901187751314125478519781547612697264927777809747926680213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f2333e3c28af679
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P03AtanH3 = N3.frac (143277536604104017045724287961306593003733808892639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42df81f44df51ae5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15317964930846648230449 : Int) * (143277536604104017045724287961306593003733808892639 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2194720281079762300007483340143410589732958584421334610099057549571764911 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH3) = N3.frac (-2194720281079762300007483340143410589732958584421334610099057549571764911) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2194720281079762300007483340143410589732958584421334610099057549571764911 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213451414486021528901187751314125478519781547612697264927777809747926680213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH3)) = N3.frac (1213451414486021528901187751314125478519781547612697264927777809747926680213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213451414486021528901187751314125478519781547612697264927777809747926680213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213451414486021528901187751314125478519781547612697264927777809747926680213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH3)) = q11EdgeS002G033082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P03AtanDown ^ 2) 2 3 q11EdgeS002G033082P03AtanH3 q11EdgeS002G033082P03AtanH2 q11EdgeS002G033082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c536c0ac489b7f6a : q11EdgeS002G033082P03AtanH1 = N3.frac (2448477420276268006918506269043567048751513823453614808954834104782357785016516845239882278859339643) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P03AtanH1_exact : hsum (-q11EdgeS002G033082P03AtanDown ^ 2) 1 5 = q11EdgeS002G033082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123765766393 : Int) * (123765766393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15317964930846648230449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03AtanDown ^ 2) = (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) := pow_two q11EdgeS002G033082P03AtanDown
  have hBridge8 : (q11EdgeS002G033082P03AtanDown ^ 2) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P03AtanDown ^ 2)) = N3.frac (-15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P03AtanH1 = N3.frac (2448477420276268006918506269043567048751513823453614808954834104782357785016516845239882278859339643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c536c0ac489b7f6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P03AtanH2 = N3.frac (1213451414486021528901187751314125478519781547612697264927777809747926680213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f2333e3c28af679
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15317964930846648230449 : Int) * (1213451414486021528901187751314125478519781547612697264927777809747926680213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18587606212383138247743801582265643614609899868319140333998952252305998260122990036638931552405637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH2) = N3.frac (-18587606212383138247743801582265643614609899868319140333998952252305998260122990036638931552405637) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18587606212383138247743801582265643614609899868319140333998952252305998260122990036638931552405637 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448477420276268006918506269043567048751513823453614808954834104782357785016516845239882278859339643 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH2)) = N3.frac (2448477420276268006918506269043567048751513823453614808954834104782357785016516845239882278859339643) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448477420276268006918506269043567048751513823453614808954834104782357785016516845239882278859339643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448477420276268006918506269043567048751513823453614808954834104782357785016516845239882278859339643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH2)) = q11EdgeS002G033082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P03AtanDown ^ 2) 1 4 q11EdgeS002G033082P03AtanH2 q11EdgeS002G033082P03AtanH1 q11EdgeS002G033082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_78691130cd224f24 : q11EdgeS002G033082P03AtanH0 = N3.frac (8909990136313376519841330019812474414435515233971674434339598906470485836960780916618624161777521794550654437424647439158133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P03AtanH0_exact : hsum (-q11EdgeS002G033082P03AtanDown ^ 2) 0 6 = q11EdgeS002G033082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123765766393 : Int) * (123765766393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15317964930846648230449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P03AtanDown ^ 2) = (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) := pow_two q11EdgeS002G033082P03AtanDown
  have hBridge8 : (q11EdgeS002G033082P03AtanDown ^ 2) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P03AtanDown ^ 2)) = N3.frac (-15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P03AtanH0 = N3.frac (8909990136313376519841330019812474414435515233971674434339598906470485836960780916618624161777521794550654437424647439158133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78691130cd224f24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P03AtanH1 = N3.frac (2448477420276268006918506269043567048751513823453614808954834104782357785016516845239882278859339643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c536c0ac489b7f6a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15317964930846648230449 : Int) * (2448477420276268006918506269043567048751513823453614808954834104782357785016516845239882278859339643 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-37505691257761743316429911177961730116915338181585037618635763942858173327573822773096987338155791374750053460922625389707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH1) = N3.frac (-37505691257761743316429911177961730116915338181585037618635763942858173327573822773096987338155791374750053460922625389707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-37505691257761743316429911177961730116915338181585037618635763942858173327573822773096987338155791374750053460922625389707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8909990136313376519841330019812474414435515233971674434339598906470485836960780916618624161777521794550654437424647439158133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH1)) = N3.frac (8909990136313376519841330019812474414435515233971674434339598906470485836960780916618624161777521794550654437424647439158133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8909990136313376519841330019812474414435515233971674434339598906470485836960780916618624161777521794550654437424647439158133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8909990136313376519841330019812474414435515233971674434339598906470485836960780916618624161777521794550654437424647439158133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P03AtanDown ^ 2)) * q11EdgeS002G033082P03AtanH1)) = q11EdgeS002G033082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P03AtanDown ^ 2) 0 5 q11EdgeS002G033082P03AtanH1 q11EdgeS002G033082P03AtanH0 q11EdgeS002G033082P03AtanH1_exact hBridge33
theorem q11EdgeS002G033082P03AtanP0_exact : (q11EdgeS002G033082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G033082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62ef919a2a5c8dea : q11EdgeS002G033082P03AtanP1 = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P03AtanP1_exact : (q11EdgeS002G033082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G033082P03AtanP1 = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62ef919a2a5c8dea
  have hBridge2 : q11EdgeS002G033082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123765766393 : Int) * (123765766393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15317964930846648230449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P03AtanDown ^ 2) = (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) := pow_two q11EdgeS002G033082P03AtanDown
  have hBridge10 : (q11EdgeS002G033082P03AtanDown ^ 2) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15317964930846648230449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15317964930846648230449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P03AtanP0 * (q11EdgeS002G033082P03AtanDown ^ 2)) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15317964930846648230449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15317964930846648230449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P03AtanP0 * (q11EdgeS002G033082P03AtanDown ^ 2)) = q11EdgeS002G033082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P03AtanDown ^ 2) 0 q11EdgeS002G033082P03AtanP0 q11EdgeS002G033082P03AtanP1 q11EdgeS002G033082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_707055d1cb62560e : q11EdgeS002G033082P03AtanP2 = N3.frac (234640049622647760704845493533262423010741601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P03AtanP2_exact : (q11EdgeS002G033082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G033082P03AtanP2 = N3.frac (234640049622647760704845493533262423010741601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_707055d1cb62560e
  have hBridge2 : q11EdgeS002G033082P03AtanP1 = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62ef919a2a5c8dea
  have hBridge3 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123765766393 : Int) * (123765766393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15317964930846648230449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P03AtanDown ^ 2) = (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) := pow_two q11EdgeS002G033082P03AtanDown
  have hBridge10 : (q11EdgeS002G033082P03AtanDown ^ 2) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15317964930846648230449 : Int) * (15317964930846648230449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (234640049622647760704845493533262423010741601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P03AtanP1 * (q11EdgeS002G033082P03AtanDown ^ 2)) = N3.frac (234640049622647760704845493533262423010741601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234640049622647760704845493533262423010741601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (234640049622647760704845493533262423010741601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P03AtanP1 * (q11EdgeS002G033082P03AtanDown ^ 2)) = q11EdgeS002G033082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P03AtanDown ^ 2) 1 q11EdgeS002G033082P03AtanP1 q11EdgeS002G033082P03AtanP2 q11EdgeS002G033082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e6b12cd67e1bebf5 : q11EdgeS002G033082P03AtanP3 = N3.frac (3594208051491835715025335627805845418245253560574043405405839208849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P03AtanP3_exact : (q11EdgeS002G033082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G033082P03AtanP3 = N3.frac (3594208051491835715025335627805845418245253560574043405405839208849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6b12cd67e1bebf5
  have hBridge2 : q11EdgeS002G033082P03AtanP2 = N3.frac (234640049622647760704845493533262423010741601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_707055d1cb62560e
  have hBridge3 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123765766393 : Int) * (123765766393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15317964930846648230449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P03AtanDown ^ 2) = (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) := pow_two q11EdgeS002G033082P03AtanDown
  have hBridge10 : (q11EdgeS002G033082P03AtanDown ^ 2) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234640049622647760704845493533262423010741601 : Int) * (15317964930846648230449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3594208051491835715025335627805845418245253560574043405405839208849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P03AtanP2 * (q11EdgeS002G033082P03AtanDown ^ 2)) = N3.frac (3594208051491835715025335627805845418245253560574043405405839208849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3594208051491835715025335627805845418245253560574043405405839208849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3594208051491835715025335627805845418245253560574043405405839208849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P03AtanP2 * (q11EdgeS002G033082P03AtanDown ^ 2)) = q11EdgeS002G033082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P03AtanDown ^ 2) 2 q11EdgeS002G033082P03AtanP2 q11EdgeS002G033082P03AtanP3 q11EdgeS002G033082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4fa05a315aa5f788 : q11EdgeS002G033082P03AtanP4 = N3.frac (55055952886918603550740676190906292016166109683726605778057747900195699352433827992043201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P03AtanP4_exact : (q11EdgeS002G033082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G033082P03AtanP4 = N3.frac (55055952886918603550740676190906292016166109683726605778057747900195699352433827992043201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4fa05a315aa5f788
  have hBridge2 : q11EdgeS002G033082P03AtanP3 = N3.frac (3594208051491835715025335627805845418245253560574043405405839208849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6b12cd67e1bebf5
  have hBridge3 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123765766393 : Int) * (123765766393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15317964930846648230449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P03AtanDown ^ 2) = (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) := pow_two q11EdgeS002G033082P03AtanDown
  have hBridge10 : (q11EdgeS002G033082P03AtanDown ^ 2) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3594208051491835715025335627805845418245253560574043405405839208849 : Int) * (15317964930846648230449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (55055952886918603550740676190906292016166109683726605778057747900195699352433827992043201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P03AtanP3 * (q11EdgeS002G033082P03AtanDown ^ 2)) = N3.frac (55055952886918603550740676190906292016166109683726605778057747900195699352433827992043201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55055952886918603550740676190906292016166109683726605778057747900195699352433827992043201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (55055952886918603550740676190906292016166109683726605778057747900195699352433827992043201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P03AtanP3 * (q11EdgeS002G033082P03AtanDown ^ 2)) = q11EdgeS002G033082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P03AtanDown ^ 2) 3 q11EdgeS002G033082P03AtanP3 q11EdgeS002G033082P03AtanP4 q11EdgeS002G033082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_72a90e930b461d05 : q11EdgeS002G033082P03AtanP5 = N3.frac (843345155556164450042212302113321327700287979030924632281195519683872473909239921645308187633771548978611627249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P03AtanP5_exact : (q11EdgeS002G033082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G033082P03AtanP5 = N3.frac (843345155556164450042212302113321327700287979030924632281195519683872473909239921645308187633771548978611627249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72a90e930b461d05
  have hBridge2 : q11EdgeS002G033082P03AtanP4 = N3.frac (55055952886918603550740676190906292016166109683726605778057747900195699352433827992043201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4fa05a315aa5f788
  have hBridge3 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123765766393 : Int) * (123765766393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15317964930846648230449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P03AtanDown ^ 2) = (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) := pow_two q11EdgeS002G033082P03AtanDown
  have hBridge10 : (q11EdgeS002G033082P03AtanDown ^ 2) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55055952886918603550740676190906292016166109683726605778057747900195699352433827992043201 : Int) * (15317964930846648230449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (843345155556164450042212302113321327700287979030924632281195519683872473909239921645308187633771548978611627249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P03AtanP4 * (q11EdgeS002G033082P03AtanDown ^ 2)) = N3.frac (843345155556164450042212302113321327700287979030924632281195519683872473909239921645308187633771548978611627249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (843345155556164450042212302113321327700287979030924632281195519683872473909239921645308187633771548978611627249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (843345155556164450042212302113321327700287979030924632281195519683872473909239921645308187633771548978611627249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P03AtanP4 * (q11EdgeS002G033082P03AtanDown ^ 2)) = q11EdgeS002G033082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P03AtanDown ^ 2) 4 q11EdgeS002G033082P03AtanP4 q11EdgeS002G033082P03AtanP5 q11EdgeS002G033082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4f16d5016c3badec : q11EdgeS002G033082P03AtanP6 = N3.frac (12918331517408738374668708335448301292471470898863858966830737626759843450852614700637816618307559860569534172705077645129182239904801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P03AtanP6_exact : (q11EdgeS002G033082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G033082P03AtanP6 = N3.frac (12918331517408738374668708335448301292471470898863858966830737626759843450852614700637816618307559860569534172705077645129182239904801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4f16d5016c3badec
  have hBridge2 : q11EdgeS002G033082P03AtanP5 = N3.frac (843345155556164450042212302113321327700287979030924632281195519683872473909239921645308187633771548978611627249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72a90e930b461d05
  have hBridge3 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123765766393 : Int) * (123765766393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15317964930846648230449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P03AtanDown ^ 2) = (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanDown) := pow_two q11EdgeS002G033082P03AtanDown
  have hBridge10 : (q11EdgeS002G033082P03AtanDown ^ 2) = N3.frac (15317964930846648230449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (843345155556164450042212302113321327700287979030924632281195519683872473909239921645308187633771548978611627249 : Int) * (15317964930846648230449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12918331517408738374668708335448301292471470898863858966830737626759843450852614700637816618307559860569534172705077645129182239904801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P03AtanP5 * (q11EdgeS002G033082P03AtanDown ^ 2)) = N3.frac (12918331517408738374668708335448301292471470898863858966830737626759843450852614700637816618307559860569534172705077645129182239904801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12918331517408738374668708335448301292471470898863858966830737626759843450852614700637816618307559860569534172705077645129182239904801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12918331517408738374668708335448301292471470898863858966830737626759843450852614700637816618307559860569534172705077645129182239904801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P03AtanP5 * (q11EdgeS002G033082P03AtanDown ^ 2)) = q11EdgeS002G033082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P03AtanDown ^ 2) 5 q11EdgeS002G033082P03AtanP5 q11EdgeS002G033082P03AtanP6 q11EdgeS002G033082P03AtanP5_exact hBridge19
def q11EdgeS002G033082P03AtanSeries : QI := ⟨((17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727 : Rat) / (45045 * 2 ^ 520)), ((17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G033082P03AtanShifted : QI := ⟨((17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727 : Rat) / (45045 * 2 ^ 520)), ((17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G033082P03AtanPositive : QI := ⟨((4301714179586075372199891162062095044148021762131309472530198511380824652533192190937344448900344838077645514918091645462974523382796572091077327477412663171517399443255374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4301714179588968804346409650082225749402885399180147886455211425488471092209933770831645387518328360638244844264003342958052092256982375460779064547902493958885286802129374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G033082P03AtanValue : QI := ⟨((801930927645 : Rat) / 549755813888), ((400965463823 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_44270290e0d7c843 : q11EdgeS002G033082P03AtanSeries.lo = N3.frac (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1098528797c349d : q11EdgeS002G033082P03AtanSeries.hi = N3.frac (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P03AtanSeries_exact : atser q11EdgeS002G033082P03AtanRatio = q11EdgeS002G033082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082P03AtanRatio q11EdgeS002G033082P03AtanDown q11EdgeS002G033082P03AtanUp q11EdgeS002G033082P03AtanH0 q11EdgeS002G033082P03AtanP6 q11EdgeS002G033082P03AtanSeries
    q11EdgeS002G033082P03AtanDown_exact q11EdgeS002G033082P03AtanUp_exact q11EdgeS002G033082P03AtanH0_exact q11EdgeS002G033082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P03AtanDown = N3.frac (123765766393) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082P03AtanUp = N3.frac (61882883197) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G033082P03AtanH0 = N3.frac (8909990136313376519841330019812474414435515233971674434339598906470485836960780916618624161777521794550654437424647439158133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78691130cd224f24
  have hBridge7 : q11EdgeS002G033082P03AtanP6 = N3.frac (12918331517408738374668708335448301292471470898863858966830737626759843450852614700637816618307559860569534172705077645129182239904801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4f16d5016c3badec
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (123765766393 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123765766393 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G033082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (123765766393 : Int) * (8909990136313376519841330019812474414435515233971674434339598906470485836960780916618624161777521794550654437424647439158133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1102751757774895584595733380658528770044315445410330995619525215487544406246503096029073049479622202062822437507567751495231169464024269 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanH0) = N3.frac (1102751757774895584595733380658528770044315445410330995619525215487544406246503096029073049479622202062822437507567751495231169464024269) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (123765766393 : Int) * (12918331517408738374668708335448301292471470898863858966830737626759843450852614700637816618307559860569534172705077645129182239904801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1598847200770939126376101864612146338692704036885882097999271408685434010051475687712377639683026700729112618351847156711984923411182083125152793 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanP6) = N3.frac (1598847200770939126376101864612146338692704036885882097999271408685434010051475687712377639683026700729112618351847156711984923411182083125152793) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1598847200770939126376101864612146338692704036885882097999271408685434010051475687712377639683026700729112618351847156711984923411182083125152793 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1598847200770939126376101864612146338692704036885882097999271408685434010051475687712377639683026700729112618351847156711984923411182083125152793 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanP6) / (13 : Rat)) = N3.frac (1598847200770939126376101864612146338692704036885882097999271408685434010051475687712377639683026700729112618351847156711984923411182083125152793) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1102751757774895584595733380658528770044315445410330995619525215487544406246503096029073049479622202062822437507567751495231169464024269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1598847200770939126376101864612146338692704036885882097999271408685434010051475687712377639683026700729112618351847156711984923411182083125152793 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanH0) - ((q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanP6) / (13 : Rat))) = N3.frac (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1102751757774895584595733380658528770044315445410330995619525215487544406246503096029073049479622202062822437507567751495231169464024269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1598847200770939126376101864612146338692704036885882097999271408685434010051475687712377639683026700729112618351847156711984923411182083125152793 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17330885943798892650990717891742127825888532884342394546909777070757231782685225590666234917288852159707180226596710397481442645438750043822843920403086560837217 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanH0) + ((q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanP6) / (13 : Rat))) = N3.frac (17330885943798892650990717891742127825888532884342394546909777070757231782685225590666234917288852159707180226596710397481442645438750043822843920403086560837217) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61882883197 : Int) * 1099511627776 - (123765766393 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G033082P03AtanUp - q11EdgeS002G033082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17330885943798892650990717891742127825888532884342394546909777070757231782685225590666234917288852159707180226596710397481442645438750043822843920403086560837217 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanH0) + ((q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P03AtanUp - q11EdgeS002G033082P03AtanDown)) = N3.frac (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G033082P03AtanSeries.lo = N3.frac (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44270290e0d7c843
  have hBridge52 : q11EdgeS002G033082P03AtanSeries.hi = N3.frac (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1098528797c349d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanH0) - ((q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanP6) / (13 : Rat))) = q11EdgeS002G033082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanH0) + ((q11EdgeS002G033082P03AtanDown * q11EdgeS002G033082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P03AtanUp - q11EdgeS002G033082P03AtanDown)) = q11EdgeS002G033082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8bb369a2d2147573 : q11EdgeS002G033082P03AtanShifted.lo = N3.frac (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf341765095f2379 : q11EdgeS002G033082P03AtanShifted.hi = N3.frac (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P03AtanShifted_exact : atanS q11EdgeS002G033082P03AtanReduced = q11EdgeS002G033082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082P03AtanReduced q11EdgeS002G033082P03AtanRatio q11EdgeS002G033082P03AtanIndex q11EdgeS002G033082P03AtanSeries q11EdgeS002G033082P03AtanShifted
    q11EdgeS002G033082P03AtanIndex_exact q11EdgeS002G033082P03AtanRatio_exact q11EdgeS002G033082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P03AtanSeries.lo = N3.frac (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44270290e0d7c843
  have hBridge5 : q11EdgeS002G033082P03AtanSeries.hi = N3.frac (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1098528797c349d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G033082P03AtanSeries.lo) = N3.frac (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G033082P03AtanSeries.hi) = N3.frac (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G033082P03AtanShifted.lo = N3.frac (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bb369a2d2147573
  have hBridge17 : q11EdgeS002G033082P03AtanShifted.hi = N3.frac (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf341765095f2379
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G033082P03AtanSeries.lo) = q11EdgeS002G033082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G033082P03AtanSeries.hi) = q11EdgeS002G033082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G033082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_40e3dd7e6cf86157 : q11EdgeS002G033082P03AtanPositive.lo = N3.frac (4301714179586075372199891162062095044148021762131309472530198511380824652533192190937344448900344838077645514918091645462974523382796572091077327477412663171517399443255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f06e6c5df664c880 : q11EdgeS002G033082P03AtanPositive.hi = N3.frac (4301714179588968804346409650082225749402885399180147886455211425488471092209933770831645387518328360638244844264003342958052092256982375460779064547902493958885286802129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P03AtanPositive_exact : atanP q11EdgeS002G033082P03AtanMagnitude = q11EdgeS002G033082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082P03AtanMagnitude q11EdgeS002G033082P03AtanReduced q11EdgeS002G033082P03AtanShifted q11EdgeS002G033082P03AtanPositive
    q11EdgeS002G033082P03AtanReduced_exact q11EdgeS002G033082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P03AtanMagnitude = N3.frac (11288296360847717) (1270659277343750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt7 : (1 : Int) * 1270659277343750 < (11288296360847717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10017637083503966 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082P03AtanShifted.lo = N3.frac (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bb369a2d2147573
  have hBridge24 : q11EdgeS002G033082P03AtanShifted.hi = N3.frac (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf341765095f2379
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17330885943939511814439701761804711873104566060584840150246120696247682507931550460641371259647171348119675222437604801593806406767075497887317461214708401815137 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4301714179586075372199891162062095044148021762131309472530198511380824652533192190937344448900344838077645514918091645462974523382796572091077327477412663171517399443255374307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P03AtanShifted.hi) = N3.frac (4301714179586075372199891162062095044148021762131309472530198511380824652533192190937344448900344838077645514918091645462974523382796572091077327477412663171517399443255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17330885943787812639889375283596341439966770710215254107934157907818096831823035532976578190773005382664176851560657647036264344642735988303604428567029251981727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4301714179588968804346409650082225749402885399180147886455211425488471092209933770831645387518328360638244844264003342958052092256982375460779064547902493958885286802129374749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P03AtanShifted.lo) = N3.frac (4301714179588968804346409650082225749402885399180147886455211425488471092209933770831645387518328360638244844264003342958052092256982375460779064547902493958885286802129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082P03AtanPositive.lo = N3.frac (4301714179586075372199891162062095044148021762131309472530198511380824652533192190937344448900344838077645514918091645462974523382796572091077327477412663171517399443255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40e3dd7e6cf86157
  have hBridge46 : q11EdgeS002G033082P03AtanPositive.hi = N3.frac (4301714179588968804346409650082225749402885399180147886455211425488471092209933770831645387518328360638244844264003342958052092256982375460779064547902493958885286802129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f06e6c5df664c880
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4301714179586075372199891162062095044148021762131309472530198511380824652533192190937344448900344838077645514918091645462974523382796572091077327477412663171517399443255374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4301714179586075372199891162062095044148021762131309472530198511380824652533192190937344448900344838077645514918091645462974523382796572091077327477412663171517399443255374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P03AtanShifted.hi) = q11EdgeS002G033082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4301714179588968804346409650082225749402885399180147886455211425488471092209933770831645387518328360638244844264003342958052092256982375460779064547902493958885286802129374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4301714179588968804346409650082225749402885399180147886455211425488471092209933770831645387518328360638244844264003342958052092256982375460779064547902493958885286802129374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P03AtanShifted.lo) = q11EdgeS002G033082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082P03AtanValue_exact : atanI q11EdgeS002G033082P03AtanArgument = q11EdgeS002G033082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082P03AtanArgument q11EdgeS002G033082P03AtanMagnitude q11EdgeS002G033082P03AtanPositive q11EdgeS002G033082P03AtanValue
    q11EdgeS002G033082P03AtanMagnitude_exact q11EdgeS002G033082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P03AtanArgument = N3.frac (11288296360847717) (1270659277343750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt7 : (0 : Int) * 1270659277343750 ≤ (11288296360847717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11288296360847717 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P03AtanPositive.lo = N3.frac (4301714179586075372199891162062095044148021762131309472530198511380824652533192190937344448900344838077645514918091645462974523382796572091077327477412663171517399443255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40e3dd7e6cf86157
  have hBridge10 : q11EdgeS002G033082P03AtanPositive.hi = N3.frac (4301714179588968804346409650082225749402885399180147886455211425488471092209933770831645387518328360638244844264003342958052092256982375460779064547902493958885286802129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f06e6c5df664c880
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1603861855290 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4301714179586075372199891162062095044148021762131309472530198511380824652533192190937344448900344838077645514918091645462974523382796572091077327477412663171517399443255374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1413551124818226117234952361265272423679200000727535406784579220894625608707177693527001779667542525144368734292014147908622889366831174582878280143107405760112748749737951232 rfl
  have hInt13 : (4301714179586075372199891162062095044148021762131309472530198511380824652533192190937344448900344838077645514918091645462974523382796572091077327477412663171517399443255374307 : Int) * 1099511627776 < ((1603861855290 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1535446473835408093459930236606711652552772818552661662060917972623181328473793612967336246508864530032865079438504720063580937055356976018865390362161432639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G033082P03AtanPositive.lo) = N3.frac (1603861855290) 1099511627776 := root129_rdn_cert (1603861855290 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1603861855292 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4301714179588968804346409650082225749402885399180147886455211425488471092209933770831645387518328360638244844264003342958052092256982375460779064547902493958885286802129374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1645915815442540400832336954447282859927212486136352730258693404641944428810985432496386470842123681224430804133534780177203472635665869970170112311504135865878453218101428223 rfl
  have hInt17 : (4301714179588968804346409650082225749402885399180147886455211425488471092209933770831645387518328360638244844264003342958052092256982375460779064547902493958885286802129374749 : Int) * 1099511627776 ≤ (1603861855292 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1303081783211093809862545643424701216304760333143844338586803788875862508369985873997951555334283373952803009596984087795000353786522280631573558193764702534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G033082P03AtanPositive.hi) = N3.frac (1603861855292) 1099511627776 := root129_rup_cert (1603861855292 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082P03AtanValue.lo = N3.frac (801930927645) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G033082P03AtanValue.hi = N3.frac (400965463823) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1603861855290 : Int) * 549755813888 = (801930927645 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082P03AtanPositive.lo) = q11EdgeS002G033082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1603861855292 : Int) * 274877906944 = (400965463823 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082P03AtanPositive.hi) = q11EdgeS002G033082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082P03 : EV := ⟨⟨((-254785208665 : Rat) / 549755813888), ((-509570417323 : Rat) / 1099511627776)⟩, ⟨((1259572396577 : Rat) / 2199023255552), ((157446549573 : Rat) / 274877906944)⟩, ⟨((801930927645 : Rat) / 549755813888), ((400965463823 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G033082P03AtU_exact : edge q11EdgeS002G033082P03U q11EdgeS002G033082Y = q11EdgeS002G033082P03 := by
  refine q11Edge082_exact q11EdgeS002G033082P03U q11EdgeS002G033082Y q11EdgeS002G033082P03LogArgument q11EdgeS002G033082P03AtanArgument q11EdgeS002G033082P03LogValue q11EdgeS002G033082P03AtanValue q11EdgeS002G033082P03
    q11EdgeS002G033082P03LogArgument_exact q11EdgeS002G033082P03AtanArgument_exact q11EdgeS002G033082P03LogValue_exact q11EdgeS002G033082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P03U = N3.frac (33864889082543151) (19218764272370000) := rfl
  have hBridge5 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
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
  have hInt17 : 0 < (19218764272370000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19218764272369999 rfl
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (33864889082543151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33864889082543151 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082P03LogValue.lo = N3.frac (1259572396577) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G033082P03LogValue.hi = N3.frac (157446549573) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1259572396577 : Int) * (2199023255552 : Int) = (1259572396577 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P03LogValue.lo) = N3.frac (1259572396577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (157446549573 : Int) * (274877906944 : Int) = (157446549573 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P03LogValue.hi) = N3.frac (157446549573) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082P03AtanValue.lo = N3.frac (801930927645) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G033082P03AtanValue.hi = N3.frac (400965463823) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1259572396577 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-939450858975 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P03LogValue.lo) - (1 : Rat)) = N3.frac (-939450858975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33864889082543151 : Int) * (-939450858975 : Int) * (1690500383116541673707929600 : Int) = (-1272575965507530515378125209 : Int) * 19218764272370000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1272575965507530515378125209) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (801930927645 : Int) * (8452501915582708368539648 : Int) = (2445554335202397045703125 : Int) * 15375011417896 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082P03AtanValue.lo) = N3.frac (2445554335202397045703125) (8452501915582708368539648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1272575965507530515378125209 : Int) * 8452501915582708368539648 + (2445554335202397045703125 : Int) * 1690500383116541673707929600) * (1690500383116541673707929600 : Int) = (-783465098467051106237500209 : Int) * 1690500383116541673707929600 * 8452501915582708368539648 := rfl
  have hBridge57 : ((q11EdgeS002G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P03AtanValue.lo)) = N3.frac (-783465098467051106237500209) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((157446549573 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-117431357371 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P03LogValue.hi) - (1 : Rat)) = N3.frac (-117431357371) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5282813697239192730337280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (33864889082543151 : Int) * (-117431357371 : Int) * (5282813697239192730337280000 : Int) = (-3976799892181401082609416021 : Int) * 19218764272370000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P03LogValue.hi) - (1 : Rat))) = N3.frac (-3976799892181401082609416021) (5282813697239192730337280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4226250957791354184269824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (400965463823 : Int) * (4226250957791354184269824 : Int) = (1222777167602723313984375 : Int) * 15375011417896 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082P03AtanValue.hi) = N3.frac (1222777167602723313984375) (4226250957791354184269824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5282813697239192730337280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4226250957791354184269824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5282813697239192730337280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3976799892181401082609416021 : Int) * 4226250957791354184269824 + (1222777167602723313984375 : Int) * 5282813697239192730337280000) * (5282813697239192730337280000 : Int) = (-2448328432677996940128947271 : Int) * 5282813697239192730337280000 * 4226250957791354184269824 := rfl
  have hBridge77 : ((q11EdgeS002G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P03AtanValue.hi)) = N3.frac (-2448328432677996940128947271) (5282813697239192730337280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1690500383116541673707929600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-509570417330 : Int) * 1690500383116541673707929600 ≤ (-783465098467051106237500209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29542575911013151529762816 rfl
  have hInt80 : (-783465098467051106237500209 : Int) * 1099511627776 < ((-509570417330 : Int)+1) * 1690500383116541673707929600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1660957807205528522178166783 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P03AtanValue.lo))) = N3.frac (-509570417330) 1099511627776 := root129_rdn_cert (-509570417330 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5282813697239192730337280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-509570417323 : Int)-1) * 5282813697239192730337280000 < (-2448328432677996940128947271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3071579746508735600555720703 rfl
  have hInt84 : (-2448328432677996940128947271 : Int) * 1099511627776 ≤ (-509570417323 : Int) * 5282813697239192730337280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211233950730457129781559296 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P03AtanValue.hi))) = N3.frac (-509570417323) 1099511627776 := root129_rup_cert (-509570417323 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082P03.g.lo = N3.frac (-254785208665) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-509570417330 : Int) * 549755813888 = (-254785208665 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P03AtanValue.lo))) = q11EdgeS002G033082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082P03.g.hi = N3.frac (-509570417323) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-509570417323 : Int) * 1099511627776 = (-509570417323 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P03AtanValue.hi))) = q11EdgeS002G033082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082P03.l.lo = N3.frac (1259572396577) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1259572396577 : Int) * 2199023255552 = (1259572396577 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P03LogValue.lo) = q11EdgeS002G033082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082P03.l.hi = N3.frac (157446549573) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (157446549573 : Int) * 274877906944 = (157446549573 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P03LogValue.hi) = q11EdgeS002G033082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082P03.a.lo = N3.frac (801930927645) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (801930927645 : Int) * 549755813888 = (801930927645 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G033082P03AtanValue.lo = q11EdgeS002G033082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082P03.a.hi = N3.frac (400965463823) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (400965463823 : Int) * 274877906944 = (400965463823 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G033082P03AtanValue.hi = q11EdgeS002G033082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082P03_exact : edge (q11EdgeS002G033082X - pinnedEdge 3) q11EdgeS002G033082Y = q11EdgeS002G033082P03 := by
  rw [q11EdgeS002G033082P03U_exact]
  exact q11EdgeS002G033082P03AtU_exact

end Li2Lean.P0.Q11Data
end
