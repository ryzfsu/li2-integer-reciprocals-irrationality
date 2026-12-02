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
def q11EdgeS003G034082P07U : Rat := ((191016198508364339963 : Rat) / 163466555435724325625)
def q11EdgeS003G034082P07LogArgument : Rat := ((42400365961412153597030009119016638841369 : Rat) / 26721314746020734069089631691361031640625)
def q11EdgeS003G034082P07AtanArgument : Rat := ((191016198508364339963 : Rat) / 76897190253125000000)
theorem q11EdgeS003G034082P07U_exact : q11EdgeS003G034082X - pinnedEdge 7 = q11EdgeS003G034082P07U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163466555435724325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 32 - (36 : Int) * 1307732443485794605000) * (163466555435724325625 : Int) = (191016198508364339963 : Int) * 1307732443485794605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G034082X - pinnedEdge 7) = N3.frac (191016198508364339963) (163466555435724325625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082P07U = N3.frac (191016198508364339963) (163466555435724325625) := rfl
  have hInt9 : (163466555435724325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (163466555435724325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (191016198508364339963 : Int) * 163466555435724325625 = (191016198508364339963 : Int) * 163466555435724325625 := rfl
  have hBridge12 : (q11EdgeS003G034082X - pinnedEdge 7) = q11EdgeS003G034082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082P07LogArgument_exact : q11EdgeS003G034082P07U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082P07LogArgument := by
  have hBridge1 : q11EdgeS003G034082P07U = N3.frac (191016198508364339963) (163466555435724325625) := rfl
  have hInt2 : (163466555435724325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (163466555435724325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26721314746020734069089631691361031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (191016198508364339963 : Int) * (191016198508364339963 : Int) * (26721314746020734069089631691361031640625 : Int) = (36487188092586851095457743494016638841369 : Int) * 163466555435724325625 * 163466555435724325625 := rfl
  have hBridge6 : (q11EdgeS003G034082P07U * q11EdgeS003G034082P07U) = N3.frac (36487188092586851095457743494016638841369) (26721314746020734069089631691361031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07U ^ 2) = (q11EdgeS003G034082P07U * q11EdgeS003G034082P07U) := pow_two q11EdgeS003G034082P07U
  have hBridge8 : (q11EdgeS003G034082P07U ^ 2) = N3.frac (36487188092586851095457743494016638841369) (26721314746020734069089631691361031640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt10 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123035504405000000 : Int) * (123035504405000000 : Int) * (68406565749813079216869457129884241 : Int) = (15137735344192774404025000000000000 : Int) * 261546488697158921 * 261546488697158921 := rfl
  have hBridge14 : (q11EdgeS003G034082Y * q11EdgeS003G034082Y) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G034082Y ^ 2) = (q11EdgeS003G034082Y * q11EdgeS003G034082Y) := pow_two q11EdgeS003G034082Y
  have hBridge16 : (q11EdgeS003G034082Y ^ 2) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := hBridge15.trans hBridge14
  have hInt17 : (26721314746020734069089631691361031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26721314746020734069089631691361031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((36487188092586851095457743494016638841369 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 26721314746020734069089631691361031640625) * (26721314746020734069089631691361031640625 : Int) = (42400365961412153597030009119016638841369 : Int) * 26721314746020734069089631691361031640625 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082P07U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (42400365961412153597030009119016638841369) (26721314746020734069089631691361031640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082P07LogArgument = N3.frac (42400365961412153597030009119016638841369) (26721314746020734069089631691361031640625) := rfl
  have hInt23 : (26721314746020734069089631691361031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26721314746020734069089631691361031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42400365961412153597030009119016638841369 : Int) * 26721314746020734069089631691361031640625 = (42400365961412153597030009119016638841369 : Int) * 26721314746020734069089631691361031640625 := rfl
  have hBridge26 : ((q11EdgeS003G034082P07U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082P07AtanArgument_exact : q11EdgeS003G034082P07U / q11EdgeS003G034082Y = q11EdgeS003G034082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G034082P07U = N3.frac (191016198508364339963) (163466555435724325625) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (163466555435724325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76897190253125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (191016198508364339963 : Int) * 261546488697158921 * (76897190253125000000 : Int) = (191016198508364339963 : Int) * 163466555435724325625 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082P07U / q11EdgeS003G034082Y) = N3.frac (191016198508364339963) (76897190253125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082P07AtanArgument = N3.frac (191016198508364339963) (76897190253125000000) := rfl
  have hInt10 : (76897190253125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (76897190253125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (191016198508364339963 : Int) * 76897190253125000000 = (191016198508364339963 : Int) * 76897190253125000000 := rfl
  have hBridge13 : (q11EdgeS003G034082P07U / q11EdgeS003G034082Y) = q11EdgeS003G034082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082P07LogK : Int := 1
def q11EdgeS003G034082P07LogDown : Rat := ((436165808453 : Rat) / 549755813888)
def q11EdgeS003G034082P07LogUp : Rat := ((872331616907 : Rat) / 1099511627776)
def q11EdgeS003G034082P07LogY : Rat := ((-113590005435 : Rat) / 985921622341)
theorem q11EdgeS003G034082P07LogK_exact : logRed q11EdgeS003G034082P07LogArgument = q11EdgeS003G034082P07LogK := by
  have hBridge1 : q11EdgeS003G034082P07LogArgument = N3.frac (42400365961412153597030009119016638841369) (26721314746020734069089631691361031640625) := rfl
  have hInt2 : (26721314746020734069089631691361031640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5623466961049293213681111547551347403146 : Int) * 42400365961412153597030009119016638841369 + (8923103499460396076118920012410943708267 : Int) * 26721314746020734069089631691361031640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082P07LogArgument.num = (42400365961412153597030009119016638841369 : Int) ∧ q11EdgeS003G034082P07LogArgument.den = (26721314746020734069089631691361031640625 : Nat) := N3.canonical hInt2 (-5623466961049293213681111547551347403146) (8923103499460396076118920012410943708267) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 42400365961412153597030009119016638841369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (42400365961412153597030009119016638841369 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 42400365961412153597030009119016638841369 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 26721314746020734069089631691361031640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26721314746020734069089631691361031640625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26721314746020734069089631691361031640625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (26721314746020734069089631691361031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26721314746020734069089631691361031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42400365961412153597030009119016638841369 : Int) * 1 * (26721314746020734069089631691361031640625 : Int) = (42400365961412153597030009119016638841369 : Int) * 26721314746020734069089631691361031640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082P07LogArgument / pow2z (0 : Int)) = N3.frac (42400365961412153597030009119016638841369) (26721314746020734069089631691361031640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (26721314746020734069089631691361031640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26721314746020734069089631691361031640624 rfl
  have hInt41 : (4 : Int) * 26721314746020734069089631691361031640625 < (42400365961412153597030009119016638841369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20315838900153524514731500591605789961606 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G034082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G034082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 42400365961412153597030009119016638841369 : Int) - (Nat.log2 26721314746020734069089631691361031640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G034082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G034082P07LogDown_exact : rdn (q11EdgeS003G034082P07LogArgument / pow2z q11EdgeS003G034082P07LogK) = q11EdgeS003G034082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G034082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P07LogArgument = N3.frac (42400365961412153597030009119016638841369) (26721314746020734069089631691361031640625) := rfl
  have hInt10 : (26721314746020734069089631691361031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53442629492041468138179263382722063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42400365961412153597030009119016638841369 : Int) * 1 * (53442629492041468138179263382722063281250 : Int) = (42400365961412153597030009119016638841369 : Int) * 26721314746020734069089631691361031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P07LogArgument / pow2z q11EdgeS003G034082P07LogK) = N3.frac (42400365961412153597030009119016638841369) (53442629492041468138179263382722063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (53442629492041468138179263382722063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872331616906 : Int) * 53442629492041468138179263382722063281250 ≤ (42400365961412153597030009119016638841369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29564845320200628040131723168671505452844 rfl
  have hInt18 : (42400365961412153597030009119016638841369 : Int) * 1099511627776 < ((872331616906 : Int)+1) * 53442629492041468138179263382722063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23877784171840840098047540214050557828405 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082P07LogArgument / pow2z q11EdgeS003G034082P07LogK)) = N3.frac (872331616906) 1099511627776 := root129_rdn_cert (872331616906 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P07LogDown = N3.frac (436165808453) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872331616906 : Int) * 549755813888 = (436165808453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082P07LogArgument / pow2z q11EdgeS003G034082P07LogK)) = q11EdgeS003G034082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P07LogUp_exact : rup (q11EdgeS003G034082P07LogArgument / pow2z q11EdgeS003G034082P07LogK) = q11EdgeS003G034082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G034082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P07LogArgument = N3.frac (42400365961412153597030009119016638841369) (26721314746020734069089631691361031640625) := rfl
  have hInt10 : (26721314746020734069089631691361031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53442629492041468138179263382722063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42400365961412153597030009119016638841369 : Int) * 1 * (53442629492041468138179263382722063281250 : Int) = (42400365961412153597030009119016638841369 : Int) * 26721314746020734069089631691361031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P07LogArgument / pow2z q11EdgeS003G034082P07LogK) = N3.frac (42400365961412153597030009119016638841369) (53442629492041468138179263382722063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (53442629492041468138179263382722063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872331616907 : Int)-1) * 53442629492041468138179263382722063281250 < (42400365961412153597030009119016638841369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29564845320200628040131723168671505452843 rfl
  have hInt18 : (42400365961412153597030009119016638841369 : Int) * 1099511627776 ≤ (872331616907 : Int) * 53442629492041468138179263382722063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23877784171840840098047540214050557828406 rfl
  have hBridge19 : (rup (q11EdgeS003G034082P07LogArgument / pow2z q11EdgeS003G034082P07LogK)) = N3.frac (872331616907) 1099511627776 := root129_rup_cert (872331616907 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P07LogUp = N3.frac (872331616907) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872331616907 : Int) * 1099511627776 = (872331616907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082P07LogArgument / pow2z q11EdgeS003G034082P07LogK)) = q11EdgeS003G034082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P07LogY_exact : logCoordinate q11EdgeS003G034082P07LogDown = q11EdgeS003G034082P07LogY := by
  have hBridge1 : q11EdgeS003G034082P07LogDown = N3.frac (436165808453) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((436165808453 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-113590005435 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082P07LogDown - (1 : Rat)) = N3.frac (-113590005435) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((436165808453 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985921622341 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082P07LogDown + (1 : Rat)) = N3.frac (985921622341) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-113590005435 : Int) * 549755813888 * (985921622341 : Int) = (-113590005435 : Int) * 549755813888 * (985921622341 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082P07LogDown - (1 : Rat)) / (q11EdgeS003G034082P07LogDown + (1 : Rat))) = N3.frac (-113590005435) (985921622341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082P07LogDown = ((q11EdgeS003G034082P07LogDown - (1 : Rat)) / (q11EdgeS003G034082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082P07LogDown = N3.frac (-113590005435) (985921622341) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hInt23 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-113590005435 : Int) * 985921622341 = (-113590005435 : Int) * 985921622341 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082P07LogDown = q11EdgeS003G034082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082P07LogH0 : Rat := ((67119291231416474103561773782558989368657329038221150563986953357016541225903446888844157784266529814533454209609261214652 : Rat) / 66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877)
def q11EdgeS003G034082P07LogH1 : Rat := ((69295953072555684240750241945931379116143119266855773624884080231994436428292111293541886409596237 : Rat) / 206229652540391401463487734585041293502964485548451380851922711775623041269956674899463076730809351)
def q11EdgeS003G034082P07LogH2 : Rat := ((71397978198283882527878524624248347628542606094758267402684417360156424032 : Rat) / 353602296686075510216695761465045253501762379331749121479899817700177995785)
def q11EdgeS003G034082P07LogH3 : Rat := ((10501978982714279563181576961899082898523944780871 : Rat) / 72754572011226295423996323869533260389372473759997)
def q11EdgeS003G034082P07LogH4 : Rat := ((10808580103407113699376116 : Rat) / 96232103094551433601707819)
def q11EdgeS003G034082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P07LogP1 : Rat := ((12902689334723329539225 : Rat) / 972041445399509430320281)
def q11EdgeS003G034082P07LogP2 : Rat := ((166479392068383156217974289874615450813600625 : Rat) / 944864571574367473038913297006925459602239918961)
def q11EdgeS003G034082P07LogP3 : Rat := ((2148031876491951010314194357129323511322148583384301141444422015625 : Rat) / 918447523859936390173235744065052606498084102160387328519220305714748041)
def q11EdgeS003G034082P07LogP4 : Rat := ((27715387983458436545095014554247348754991163433976440766115322330539104171258477000390625 : Rat) / 892769058616412993348431751450395209969543227482473510181483600760272905930548376188151847319521)
def q11EdgeS003G034082P07LogP5 : Rat := ((357603040941888296462230347133764508990171067245444271145883805657078623954972863916065100678161560926259765625 : Rat) / 867808526145457444786601698643672136058351338227973823427170133010836582283599257660192681490582651297831324394373505401)
def q11EdgeS003G034082P07LogP6 : Rat := ((4614040942425532279412604305295386076023305021910709365529972631883285318804549396934194214573537337240680875327925584222187744140625 : Rat) / 843545854084448424723830415207394575376259245955651760030421165563998862595072206399053602281150879974613483538941226844965313203209772113337681)
theorem q11EdgeS003G034082P07LogH6_exact : hsum (q11EdgeS003G034082P07LogY ^ 2) 6 0 = q11EdgeS003G034082P07LogH6 := by
  have hBridge1 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hInt2 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113590005435 : Int) * (-113590005435 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 985921622341 * 985921622341 := rfl
  have hBridge6 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07LogY ^ 2) = (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) := pow_two q11EdgeS003G034082P07LogY
  have hBridge8 : (q11EdgeS003G034082P07LogY ^ 2) = N3.frac (12902689334723329539225) (972041445399509430320281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082P07LogH5_exact : hsum (q11EdgeS003G034082P07LogY ^ 2) 5 1 = q11EdgeS003G034082P07LogH5 := by
  have hBridge1 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hInt2 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113590005435 : Int) * (-113590005435 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 985921622341 * 985921622341 := rfl
  have hBridge6 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07LogY ^ 2) = (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) := pow_two q11EdgeS003G034082P07LogY
  have hBridge8 : (q11EdgeS003G034082P07LogY ^ 2) = N3.frac (12902689334723329539225) (972041445399509430320281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12902689334723329539225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 972041445399509430320281 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH6)) = q11EdgeS003G034082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P07LogY ^ 2) 5 0 q11EdgeS003G034082P07LogH6 q11EdgeS003G034082P07LogH5 q11EdgeS003G034082P07LogH6_exact hBridge32
theorem q11EdgeS003G034082P07LogH4_exact : hsum (q11EdgeS003G034082P07LogY ^ 2) 4 2 = q11EdgeS003G034082P07LogH4 := by
  have hBridge1 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hInt2 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113590005435 : Int) * (-113590005435 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 985921622341 * 985921622341 := rfl
  have hBridge6 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07LogY ^ 2) = (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) := pow_two q11EdgeS003G034082P07LogY
  have hBridge8 : (q11EdgeS003G034082P07LogY ^ 2) = N3.frac (12902689334723329539225) (972041445399509430320281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P07LogH4 = N3.frac (10808580103407113699376116) (96232103094551433601707819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10692455899394603733523091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12902689334723329539225 : Int) * (1 : Int) * (10692455899394603733523091 : Int) = (12902689334723329539225 : Int) * 972041445399509430320281 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH5) = N3.frac (12902689334723329539225) (10692455899394603733523091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10692455899394603733523091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96232103094551433601707819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10692455899394603733523091 + (12902689334723329539225 : Int) * 9) * (96232103094551433601707819 : Int) = (10808580103407113699376116 : Int) * 9 * 10692455899394603733523091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH5)) = N3.frac (10808580103407113699376116) (96232103094551433601707819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96232103094551433601707819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96232103094551433601707819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10808580103407113699376116 : Int) * 96232103094551433601707819 = (10808580103407113699376116 : Int) * 96232103094551433601707819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH5)) = q11EdgeS003G034082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P07LogY ^ 2) 4 1 q11EdgeS003G034082P07LogH5 q11EdgeS003G034082P07LogH4 q11EdgeS003G034082P07LogH5_exact hBridge32
theorem q11EdgeS003G034082P07LogH3_exact : hsum (q11EdgeS003G034082P07LogY ^ 2) 3 3 = q11EdgeS003G034082P07LogH3 := by
  have hBridge1 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hInt2 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113590005435 : Int) * (-113590005435 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 985921622341 * 985921622341 := rfl
  have hBridge6 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07LogY ^ 2) = (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) := pow_two q11EdgeS003G034082P07LogY
  have hBridge8 : (q11EdgeS003G034082P07LogY ^ 2) = N3.frac (12902689334723329539225) (972041445399509430320281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P07LogH3 = N3.frac (10501978982714279563181576961899082898523944780871) (72754572011226295423996323869533260389372473759997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P07LogH4 = N3.frac (10808580103407113699376116) (96232103094551433601707819) := rfl
  have hInt19 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96232103094551433601707819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10393510287318042203428046267076180055624639108571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12902689334723329539225 : Int) * (10808580103407113699376116 : Int) * (10393510287318042203428046267076180055624639108571 : Int) = (15495527913748194250504384974700406128472238900 : Int) * 972041445399509430320281 * 96232103094551433601707819 := rfl
  have hBridge23 : ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH4) = N3.frac (15495527913748194250504384974700406128472238900) (10393510287318042203428046267076180055624639108571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10393510287318042203428046267076180055624639108571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72754572011226295423996323869533260389372473759997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10393510287318042203428046267076180055624639108571 + (15495527913748194250504384974700406128472238900 : Int) * 7) * (72754572011226295423996323869533260389372473759997 : Int) = (10501978982714279563181576961899082898523944780871 : Int) * 7 * 10393510287318042203428046267076180055624639108571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH4)) = N3.frac (10501978982714279563181576961899082898523944780871) (72754572011226295423996323869533260389372473759997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72754572011226295423996323869533260389372473759997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72754572011226295423996323869533260389372473759997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10501978982714279563181576961899082898523944780871 : Int) * 72754572011226295423996323869533260389372473759997 = (10501978982714279563181576961899082898523944780871 : Int) * 72754572011226295423996323869533260389372473759997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH4)) = q11EdgeS003G034082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P07LogY ^ 2) 3 2 q11EdgeS003G034082P07LogH4 q11EdgeS003G034082P07LogH3 q11EdgeS003G034082P07LogH4_exact hBridge32
theorem q11EdgeS003G034082P07LogH2_exact : hsum (q11EdgeS003G034082P07LogY ^ 2) 2 4 = q11EdgeS003G034082P07LogH2 := by
  have hBridge1 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hInt2 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113590005435 : Int) * (-113590005435 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 985921622341 * 985921622341 := rfl
  have hBridge6 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07LogY ^ 2) = (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) := pow_two q11EdgeS003G034082P07LogY
  have hBridge8 : (q11EdgeS003G034082P07LogY ^ 2) = N3.frac (12902689334723329539225) (972041445399509430320281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P07LogH2 = N3.frac (71397978198283882527878524624248347628542606094758267402684417360156424032) (353602296686075510216695761465045253501762379331749121479899817700177995785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P07LogH3 = N3.frac (10501978982714279563181576961899082898523944780871) (72754572011226295423996323869533260389372473759997) := rfl
  have hInt19 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72754572011226295423996323869533260389372473759997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70720459337215102043339152293009050700352475866349824295979963540035599157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12902689334723329539225 : Int) * (10501978982714279563181576961899082898523944780871 : Int) * (70720459337215102043339152293009050700352475866349824295979963540035599157 : Int) = (135503772213756096907874466247859385638026045681688621340890764024164975 : Int) * 972041445399509430320281 * 72754572011226295423996323869533260389372473759997 := rfl
  have hBridge23 : ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH3) = N3.frac (135503772213756096907874466247859385638026045681688621340890764024164975) (70720459337215102043339152293009050700352475866349824295979963540035599157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70720459337215102043339152293009050700352475866349824295979963540035599157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353602296686075510216695761465045253501762379331749121479899817700177995785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70720459337215102043339152293009050700352475866349824295979963540035599157 + (135503772213756096907874466247859385638026045681688621340890764024164975 : Int) * 5) * (353602296686075510216695761465045253501762379331749121479899817700177995785 : Int) = (71397978198283882527878524624248347628542606094758267402684417360156424032 : Int) * 5 * 70720459337215102043339152293009050700352475866349824295979963540035599157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH3)) = N3.frac (71397978198283882527878524624248347628542606094758267402684417360156424032) (353602296686075510216695761465045253501762379331749121479899817700177995785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353602296686075510216695761465045253501762379331749121479899817700177995785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353602296686075510216695761465045253501762379331749121479899817700177995785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71397978198283882527878524624248347628542606094758267402684417360156424032 : Int) * 353602296686075510216695761465045253501762379331749121479899817700177995785 = (71397978198283882527878524624248347628542606094758267402684417360156424032 : Int) * 353602296686075510216695761465045253501762379331749121479899817700177995785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH3)) = q11EdgeS003G034082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P07LogY ^ 2) 2 3 q11EdgeS003G034082P07LogH3 q11EdgeS003G034082P07LogH2 q11EdgeS003G034082P07LogH3_exact hBridge32
theorem q11EdgeS003G034082P07LogH1_exact : hsum (q11EdgeS003G034082P07LogY ^ 2) 1 5 = q11EdgeS003G034082P07LogH1 := by
  have hBridge1 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hInt2 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113590005435 : Int) * (-113590005435 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 985921622341 * 985921622341 := rfl
  have hBridge6 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07LogY ^ 2) = (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) := pow_two q11EdgeS003G034082P07LogY
  have hBridge8 : (q11EdgeS003G034082P07LogY ^ 2) = N3.frac (12902689334723329539225) (972041445399509430320281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P07LogH1 = N3.frac (69295953072555684240750241945931379116143119266855773624884080231994436428292111293541886409596237) (206229652540391401463487734585041293502964485548451380851922711775623041269956674899463076730809351) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P07LogH2 = N3.frac (71397978198283882527878524624248347628542606094758267402684417360156424032) (353602296686075510216695761465045253501762379331749121479899817700177995785) := rfl
  have hInt19 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353602296686075510216695761465045253501762379331749121479899817700177995785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68743217513463800487829244861680431167654828516150460283974237258541013756652224966487692243603117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12902689334723329539225 : Int) * (71397978198283882527878524624248347628542606094758267402684417360156424032 : Int) * (68743217513463800487829244861680431167654828516150460283974237258541013756652224966487692243603117 : Int) = (184245186363961250973665694750315982829430250235104446969947657817807557213295442351398055331040 : Int) * 972041445399509430320281 * 353602296686075510216695761465045253501762379331749121479899817700177995785 := rfl
  have hBridge23 : ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH2) = N3.frac (184245186363961250973665694750315982829430250235104446969947657817807557213295442351398055331040) (68743217513463800487829244861680431167654828516150460283974237258541013756652224966487692243603117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68743217513463800487829244861680431167654828516150460283974237258541013756652224966487692243603117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (206229652540391401463487734585041293502964485548451380851922711775623041269956674899463076730809351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68743217513463800487829244861680431167654828516150460283974237258541013756652224966487692243603117 + (184245186363961250973665694750315982829430250235104446969947657817807557213295442351398055331040 : Int) * 3) * (206229652540391401463487734585041293502964485548451380851922711775623041269956674899463076730809351 : Int) = (69295953072555684240750241945931379116143119266855773624884080231994436428292111293541886409596237 : Int) * 3 * 68743217513463800487829244861680431167654828516150460283974237258541013756652224966487692243603117 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH2)) = N3.frac (69295953072555684240750241945931379116143119266855773624884080231994436428292111293541886409596237) (206229652540391401463487734585041293502964485548451380851922711775623041269956674899463076730809351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (206229652540391401463487734585041293502964485548451380851922711775623041269956674899463076730809351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (206229652540391401463487734585041293502964485548451380851922711775623041269956674899463076730809351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69295953072555684240750241945931379116143119266855773624884080231994436428292111293541886409596237 : Int) * 206229652540391401463487734585041293502964485548451380851922711775623041269956674899463076730809351 = (69295953072555684240750241945931379116143119266855773624884080231994436428292111293541886409596237 : Int) * 206229652540391401463487734585041293502964485548451380851922711775623041269956674899463076730809351 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH2)) = q11EdgeS003G034082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P07LogY ^ 2) 1 4 q11EdgeS003G034082P07LogH2 q11EdgeS003G034082P07LogH1 q11EdgeS003G034082P07LogH2_exact hBridge32
theorem q11EdgeS003G034082P07LogH0_exact : hsum (q11EdgeS003G034082P07LogY ^ 2) 0 6 = q11EdgeS003G034082P07LogH0 := by
  have hBridge1 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hInt2 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113590005435 : Int) * (-113590005435 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 985921622341 * 985921622341 := rfl
  have hBridge6 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07LogY ^ 2) = (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) := pow_two q11EdgeS003G034082P07LogY
  have hBridge8 : (q11EdgeS003G034082P07LogY ^ 2) = N3.frac (12902689334723329539225) (972041445399509430320281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P07LogH0 = N3.frac (67119291231416474103561773782558989368657329038221150563986953357016541225903446888844157784266529814533454209609261214652) (66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P07LogH1 = N3.frac (69295953072555684240750241945931379116143119266855773624884080231994436428292111293541886409596237) (206229652540391401463487734585041293502964485548451380851922711775623041269956674899463076730809351) := rfl
  have hInt19 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (206229652540391401463487734585041293502964485548451380851922711775623041269956674899463076730809351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12902689334723329539225 : Int) * (69295953072555684240750241945931379116143119266855773624884080231994436428292111293541886409596237 : Int) * (66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877 : Int) = (298034718216250854993442986996234892164275994667166160094853115182124390066304049009321309491665664600442231242501298775 : Int) * 972041445399509430320281 * 206229652540391401463487734585041293502964485548451380851922711775623041269956674899463076730809351 := rfl
  have hBridge23 : ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH1) = N3.frac (298034718216250854993442986996234892164275994667166160094853115182124390066304049009321309491665664600442231242501298775) (66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877 + (298034718216250854993442986996234892164275994667166160094853115182124390066304049009321309491665664600442231242501298775 : Int) * 1) * (66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877 : Int) = (67119291231416474103561773782558989368657329038221150563986953357016541225903446888844157784266529814533454209609261214652 : Int) * 1 * 66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH1)) = N3.frac (67119291231416474103561773782558989368657329038221150563986953357016541225903446888844157784266529814533454209609261214652) (66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67119291231416474103561773782558989368657329038221150563986953357016541225903446888844157784266529814533454209609261214652 : Int) * 66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877 = (67119291231416474103561773782558989368657329038221150563986953357016541225903446888844157784266529814533454209609261214652 : Int) * 66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P07LogY ^ 2) * q11EdgeS003G034082P07LogH1)) = q11EdgeS003G034082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P07LogY ^ 2) 0 5 q11EdgeS003G034082P07LogH1 q11EdgeS003G034082P07LogH0 q11EdgeS003G034082P07LogH1_exact hBridge32
theorem q11EdgeS003G034082P07LogP0_exact : (q11EdgeS003G034082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P07LogP0 := by
  have hBridge1 : q11EdgeS003G034082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082P07LogP1_exact : (q11EdgeS003G034082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P07LogP1 := by
  have hBridge1 : q11EdgeS003G034082P07LogP1 = N3.frac (12902689334723329539225) (972041445399509430320281) := rfl
  have hBridge2 : q11EdgeS003G034082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hInt4 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113590005435 : Int) * (-113590005435 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 985921622341 * 985921622341 := rfl
  have hBridge8 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P07LogY ^ 2) = (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) := pow_two q11EdgeS003G034082P07LogY
  have hBridge10 : (q11EdgeS003G034082P07LogY ^ 2) = N3.frac (12902689334723329539225) (972041445399509430320281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12902689334723329539225 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 1 * 972041445399509430320281 := rfl
  have hBridge15 : (q11EdgeS003G034082P07LogP0 * (q11EdgeS003G034082P07LogY ^ 2)) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12902689334723329539225 : Int) * 972041445399509430320281 = (12902689334723329539225 : Int) * 972041445399509430320281 := rfl
  have hBridge19 : (q11EdgeS003G034082P07LogP0 * (q11EdgeS003G034082P07LogY ^ 2)) = q11EdgeS003G034082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P07LogY ^ 2) 0 q11EdgeS003G034082P07LogP0 q11EdgeS003G034082P07LogP1 q11EdgeS003G034082P07LogP0_exact hBridge19
theorem q11EdgeS003G034082P07LogP2_exact : (q11EdgeS003G034082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P07LogP2 := by
  have hBridge1 : q11EdgeS003G034082P07LogP2 = N3.frac (166479392068383156217974289874615450813600625) (944864571574367473038913297006925459602239918961) := rfl
  have hBridge2 : q11EdgeS003G034082P07LogP1 = N3.frac (12902689334723329539225) (972041445399509430320281) := rfl
  have hBridge3 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hInt4 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113590005435 : Int) * (-113590005435 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 985921622341 * 985921622341 := rfl
  have hBridge8 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P07LogY ^ 2) = (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) := pow_two q11EdgeS003G034082P07LogY
  have hBridge10 : (q11EdgeS003G034082P07LogY ^ 2) = N3.frac (12902689334723329539225) (972041445399509430320281) := hBridge9.trans hBridge8
  have hInt11 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (944864571574367473038913297006925459602239918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12902689334723329539225 : Int) * (12902689334723329539225 : Int) * (944864571574367473038913297006925459602239918961 : Int) = (166479392068383156217974289874615450813600625 : Int) * 972041445399509430320281 * 972041445399509430320281 := rfl
  have hBridge15 : (q11EdgeS003G034082P07LogP1 * (q11EdgeS003G034082P07LogY ^ 2)) = N3.frac (166479392068383156217974289874615450813600625) (944864571574367473038913297006925459602239918961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944864571574367473038913297006925459602239918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944864571574367473038913297006925459602239918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166479392068383156217974289874615450813600625 : Int) * 944864571574367473038913297006925459602239918961 = (166479392068383156217974289874615450813600625 : Int) * 944864571574367473038913297006925459602239918961 := rfl
  have hBridge19 : (q11EdgeS003G034082P07LogP1 * (q11EdgeS003G034082P07LogY ^ 2)) = q11EdgeS003G034082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P07LogY ^ 2) 1 q11EdgeS003G034082P07LogP1 q11EdgeS003G034082P07LogP2 q11EdgeS003G034082P07LogP1_exact hBridge19
theorem q11EdgeS003G034082P07LogP3_exact : (q11EdgeS003G034082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P07LogP3 := by
  have hBridge1 : q11EdgeS003G034082P07LogP3 = N3.frac (2148031876491951010314194357129323511322148583384301141444422015625) (918447523859936390173235744065052606498084102160387328519220305714748041) := rfl
  have hBridge2 : q11EdgeS003G034082P07LogP2 = N3.frac (166479392068383156217974289874615450813600625) (944864571574367473038913297006925459602239918961) := rfl
  have hBridge3 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hInt4 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113590005435 : Int) * (-113590005435 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 985921622341 * 985921622341 := rfl
  have hBridge8 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P07LogY ^ 2) = (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) := pow_two q11EdgeS003G034082P07LogY
  have hBridge10 : (q11EdgeS003G034082P07LogY ^ 2) = N3.frac (12902689334723329539225) (972041445399509430320281) := hBridge9.trans hBridge8
  have hInt11 : (944864571574367473038913297006925459602239918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (918447523859936390173235744065052606498084102160387328519220305714748041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166479392068383156217974289874615450813600625 : Int) * (12902689334723329539225 : Int) * (918447523859936390173235744065052606498084102160387328519220305714748041 : Int) = (2148031876491951010314194357129323511322148583384301141444422015625 : Int) * 944864571574367473038913297006925459602239918961 * 972041445399509430320281 := rfl
  have hBridge15 : (q11EdgeS003G034082P07LogP2 * (q11EdgeS003G034082P07LogY ^ 2)) = N3.frac (2148031876491951010314194357129323511322148583384301141444422015625) (918447523859936390173235744065052606498084102160387328519220305714748041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918447523859936390173235744065052606498084102160387328519220305714748041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918447523859936390173235744065052606498084102160387328519220305714748041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2148031876491951010314194357129323511322148583384301141444422015625 : Int) * 918447523859936390173235744065052606498084102160387328519220305714748041 = (2148031876491951010314194357129323511322148583384301141444422015625 : Int) * 918447523859936390173235744065052606498084102160387328519220305714748041 := rfl
  have hBridge19 : (q11EdgeS003G034082P07LogP2 * (q11EdgeS003G034082P07LogY ^ 2)) = q11EdgeS003G034082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P07LogY ^ 2) 2 q11EdgeS003G034082P07LogP2 q11EdgeS003G034082P07LogP3 q11EdgeS003G034082P07LogP2_exact hBridge19
theorem q11EdgeS003G034082P07LogP4_exact : (q11EdgeS003G034082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P07LogP4 := by
  have hBridge1 : q11EdgeS003G034082P07LogP4 = N3.frac (27715387983458436545095014554247348754991163433976440766115322330539104171258477000390625) (892769058616412993348431751450395209969543227482473510181483600760272905930548376188151847319521) := rfl
  have hBridge2 : q11EdgeS003G034082P07LogP3 = N3.frac (2148031876491951010314194357129323511322148583384301141444422015625) (918447523859936390173235744065052606498084102160387328519220305714748041) := rfl
  have hBridge3 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hInt4 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113590005435 : Int) * (-113590005435 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 985921622341 * 985921622341 := rfl
  have hBridge8 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P07LogY ^ 2) = (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) := pow_two q11EdgeS003G034082P07LogY
  have hBridge10 : (q11EdgeS003G034082P07LogY ^ 2) = N3.frac (12902689334723329539225) (972041445399509430320281) := hBridge9.trans hBridge8
  have hInt11 : (918447523859936390173235744065052606498084102160387328519220305714748041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (892769058616412993348431751450395209969543227482473510181483600760272905930548376188151847319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2148031876491951010314194357129323511322148583384301141444422015625 : Int) * (12902689334723329539225 : Int) * (892769058616412993348431751450395209969543227482473510181483600760272905930548376188151847319521 : Int) = (27715387983458436545095014554247348754991163433976440766115322330539104171258477000390625 : Int) * 918447523859936390173235744065052606498084102160387328519220305714748041 * 972041445399509430320281 := rfl
  have hBridge15 : (q11EdgeS003G034082P07LogP3 * (q11EdgeS003G034082P07LogY ^ 2)) = N3.frac (27715387983458436545095014554247348754991163433976440766115322330539104171258477000390625) (892769058616412993348431751450395209969543227482473510181483600760272905930548376188151847319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (892769058616412993348431751450395209969543227482473510181483600760272905930548376188151847319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (892769058616412993348431751450395209969543227482473510181483600760272905930548376188151847319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27715387983458436545095014554247348754991163433976440766115322330539104171258477000390625 : Int) * 892769058616412993348431751450395209969543227482473510181483600760272905930548376188151847319521 = (27715387983458436545095014554247348754991163433976440766115322330539104171258477000390625 : Int) * 892769058616412993348431751450395209969543227482473510181483600760272905930548376188151847319521 := rfl
  have hBridge19 : (q11EdgeS003G034082P07LogP3 * (q11EdgeS003G034082P07LogY ^ 2)) = q11EdgeS003G034082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P07LogY ^ 2) 3 q11EdgeS003G034082P07LogP3 q11EdgeS003G034082P07LogP4 q11EdgeS003G034082P07LogP3_exact hBridge19
theorem q11EdgeS003G034082P07LogP5_exact : (q11EdgeS003G034082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P07LogP5 := by
  have hBridge1 : q11EdgeS003G034082P07LogP5 = N3.frac (357603040941888296462230347133764508990171067245444271145883805657078623954972863916065100678161560926259765625) (867808526145457444786601698643672136058351338227973823427170133010836582283599257660192681490582651297831324394373505401) := rfl
  have hBridge2 : q11EdgeS003G034082P07LogP4 = N3.frac (27715387983458436545095014554247348754991163433976440766115322330539104171258477000390625) (892769058616412993348431751450395209969543227482473510181483600760272905930548376188151847319521) := rfl
  have hBridge3 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hInt4 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113590005435 : Int) * (-113590005435 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 985921622341 * 985921622341 := rfl
  have hBridge8 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P07LogY ^ 2) = (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) := pow_two q11EdgeS003G034082P07LogY
  have hBridge10 : (q11EdgeS003G034082P07LogY ^ 2) = N3.frac (12902689334723329539225) (972041445399509430320281) := hBridge9.trans hBridge8
  have hInt11 : (892769058616412993348431751450395209969543227482473510181483600760272905930548376188151847319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (867808526145457444786601698643672136058351338227973823427170133010836582283599257660192681490582651297831324394373505401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27715387983458436545095014554247348754991163433976440766115322330539104171258477000390625 : Int) * (12902689334723329539225 : Int) * (867808526145457444786601698643672136058351338227973823427170133010836582283599257660192681490582651297831324394373505401 : Int) = (357603040941888296462230347133764508990171067245444271145883805657078623954972863916065100678161560926259765625 : Int) * 892769058616412993348431751450395209969543227482473510181483600760272905930548376188151847319521 * 972041445399509430320281 := rfl
  have hBridge15 : (q11EdgeS003G034082P07LogP4 * (q11EdgeS003G034082P07LogY ^ 2)) = N3.frac (357603040941888296462230347133764508990171067245444271145883805657078623954972863916065100678161560926259765625) (867808526145457444786601698643672136058351338227973823427170133010836582283599257660192681490582651297831324394373505401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867808526145457444786601698643672136058351338227973823427170133010836582283599257660192681490582651297831324394373505401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (867808526145457444786601698643672136058351338227973823427170133010836582283599257660192681490582651297831324394373505401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (357603040941888296462230347133764508990171067245444271145883805657078623954972863916065100678161560926259765625 : Int) * 867808526145457444786601698643672136058351338227973823427170133010836582283599257660192681490582651297831324394373505401 = (357603040941888296462230347133764508990171067245444271145883805657078623954972863916065100678161560926259765625 : Int) * 867808526145457444786601698643672136058351338227973823427170133010836582283599257660192681490582651297831324394373505401 := rfl
  have hBridge19 : (q11EdgeS003G034082P07LogP4 * (q11EdgeS003G034082P07LogY ^ 2)) = q11EdgeS003G034082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P07LogY ^ 2) 4 q11EdgeS003G034082P07LogP4 q11EdgeS003G034082P07LogP5 q11EdgeS003G034082P07LogP4_exact hBridge19
theorem q11EdgeS003G034082P07LogP6_exact : (q11EdgeS003G034082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P07LogP6 := by
  have hBridge1 : q11EdgeS003G034082P07LogP6 = N3.frac (4614040942425532279412604305295386076023305021910709365529972631883285318804549396934194214573537337240680875327925584222187744140625) (843545854084448424723830415207394575376259245955651760030421165563998862595072206399053602281150879974613483538941226844965313203209772113337681) := rfl
  have hBridge2 : q11EdgeS003G034082P07LogP5 = N3.frac (357603040941888296462230347133764508990171067245444271145883805657078623954972863916065100678161560926259765625) (867808526145457444786601698643672136058351338227973823427170133010836582283599257660192681490582651297831324394373505401) := rfl
  have hBridge3 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hInt4 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113590005435 : Int) * (-113590005435 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 985921622341 * 985921622341 := rfl
  have hBridge8 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P07LogY ^ 2) = (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) := pow_two q11EdgeS003G034082P07LogY
  have hBridge10 : (q11EdgeS003G034082P07LogY ^ 2) = N3.frac (12902689334723329539225) (972041445399509430320281) := hBridge9.trans hBridge8
  have hInt11 : (867808526145457444786601698643672136058351338227973823427170133010836582283599257660192681490582651297831324394373505401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (843545854084448424723830415207394575376259245955651760030421165563998862595072206399053602281150879974613483538941226844965313203209772113337681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (357603040941888296462230347133764508990171067245444271145883805657078623954972863916065100678161560926259765625 : Int) * (12902689334723329539225 : Int) * (843545854084448424723830415207394575376259245955651760030421165563998862595072206399053602281150879974613483538941226844965313203209772113337681 : Int) = (4614040942425532279412604305295386076023305021910709365529972631883285318804549396934194214573537337240680875327925584222187744140625 : Int) * 867808526145457444786601698643672136058351338227973823427170133010836582283599257660192681490582651297831324394373505401 * 972041445399509430320281 := rfl
  have hBridge15 : (q11EdgeS003G034082P07LogP5 * (q11EdgeS003G034082P07LogY ^ 2)) = N3.frac (4614040942425532279412604305295386076023305021910709365529972631883285318804549396934194214573537337240680875327925584222187744140625) (843545854084448424723830415207394575376259245955651760030421165563998862595072206399053602281150879974613483538941226844965313203209772113337681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (843545854084448424723830415207394575376259245955651760030421165563998862595072206399053602281150879974613483538941226844965313203209772113337681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (843545854084448424723830415207394575376259245955651760030421165563998862595072206399053602281150879974613483538941226844965313203209772113337681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4614040942425532279412604305295386076023305021910709365529972631883285318804549396934194214573537337240680875327925584222187744140625 : Int) * 843545854084448424723830415207394575376259245955651760030421165563998862595072206399053602281150879974613483538941226844965313203209772113337681 = (4614040942425532279412604305295386076023305021910709365529972631883285318804549396934194214573537337240680875327925584222187744140625 : Int) * 843545854084448424723830415207394575376259245955651760030421165563998862595072206399053602281150879974613483538941226844965313203209772113337681 := rfl
  have hBridge19 : (q11EdgeS003G034082P07LogP5 * (q11EdgeS003G034082P07LogY ^ 2)) = q11EdgeS003G034082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P07LogY ^ 2) 5 q11EdgeS003G034082P07LogP5 q11EdgeS003G034082P07LogP6 q11EdgeS003G034082P07LogP5_exact hBridge19
def q11EdgeS003G034082P07LogPositive : QI := ⟨((126909876561 : Rat) / 274877906944), ((507639506249 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082P07LogPositive_exact : logPos q11EdgeS003G034082P07LogArgument q11EdgeS003G034082P07LogK = q11EdgeS003G034082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082P07LogArgument q11EdgeS003G034082P07LogK q11EdgeS003G034082P07LogDown q11EdgeS003G034082P07LogUp q11EdgeS003G034082P07LogY q11EdgeS003G034082P07LogH0 q11EdgeS003G034082P07LogP6 q11EdgeS003G034082P07LogPositive
    q11EdgeS003G034082P07LogDown_exact q11EdgeS003G034082P07LogUp_exact q11EdgeS003G034082P07LogY_exact q11EdgeS003G034082P07LogH0_exact q11EdgeS003G034082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P07LogDown = N3.frac (436165808453) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G034082P07LogUp = N3.frac (872331616907) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082P07LogY = N3.frac (-113590005435) (985921622341) := rfl
  have hBridge7 : q11EdgeS003G034082P07LogH0 = N3.frac (67119291231416474103561773782558989368657329038221150563986953357016541225903446888844157784266529814533454209609261214652) (66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877) := rfl
  have hBridge8 : q11EdgeS003G034082P07LogP6 = N3.frac (4614040942425532279412604305295386076023305021910709365529972631883285318804549396934194214573537337240680875327925584222187744140625) (843545854084448424723830415207394575376259245955651760030421165563998862595072206399053602281150879974613483538941226844965313203209772113337681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (436165808453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436165808452 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985921622341 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985921622340 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-113590005435 : Int) * 1 < (0 : Int) * 985921622341 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113590005434 rfl
  have hBridge16 : q11EdgeS003G034082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G034082P07LogY) = N3.frac (113590005435) (985921622341) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-113590005435) (985921622341))
  have hInt18 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65880521628358476986991874003555582097538691004916912035899911265143186684678199737516113897698475385429835036183941931769100523808057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-113590005435 : Int) * (67119291231416474103561773782558989368657329038221150563986953357016541225903446888844157784266529814533454209609261214652 : Int) * (65880521628358476986991874003555582097538691004916912035899911265143186684678199737516113897698475385429835036183941931769100523808057 : Int) = (-7624080655769945136172118636819116110593893224104123815295231347092600413235274094889041723582832679121444605658839610598655381633620 : Int) * 985921622341 * 66821256513200223248568330795562754476493053043553984403892100241834416835837142839834836474774864149933011978366759915877 := rfl
  have hBridge22 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogH0) = N3.frac (-7624080655769945136172118636819116110593893224104123815295231347092600413235274094889041723582832679121444605658839610598655381633620) (65880521628358476986991874003555582097538691004916912035899911265143186684678199737516113897698475385429835036183941931769100523808057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (65880521628358476986991874003555582097538691004916912035899911265143186684678199737516113897698475385429835036183941931769100523808057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65880521628358476986991874003555582097538691004916912035899911265143186684678199737516113897698475385429835036183941931769100523808057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7624080655769945136172118636819116110593893224104123815295231347092600413235274094889041723582832679121444605658839610598655381633620 : Int) * (65880521628358476986991874003555582097538691004916912035899911265143186684678199737516113897698475385429835036183941931769100523808057 : Int) = (-15248161311539890272344237273638232221187786448208247630590462694185200826470548189778083447165665358242889211317679221197310763267240 : Int) * 1 * 65880521628358476986991874003555582097538691004916912035899911265143186684678199737516113897698475385429835036183941931769100523808057 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogH0)) = N3.frac (-15248161311539890272344237273638232221187786448208247630590462694185200826470548189778083447165665358242889211317679221197310763267240) (65880521628358476986991874003555582097538691004916912035899911265143186684678199737516113897698475385429835036183941931769100523808057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (843545854084448424723830415207394575376259245955651760030421165563998862595072206399053602281150879974613483538941226844965313203209772113337681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (831670096977963852121860697845034097734684326268397526187224855066361920873212331084993329208052453989170694585126432420437102481179765930526786575886731221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113590005435 : Int) * (4614040942425532279412604305295386076023305021910709365529972631883285318804549396934194214573537337240680875327925584222187744140625 : Int) * (831670096977963852121860697845034097734684326268397526187224855066361920873212331084993329208052453989170694585126432420437102481179765930526786575886731221 : Int) = (524108935727428733701245661646007303655910540625500270915254992911023633648664473700481093170753662344344368531599624519073856104523983154296875 : Int) * 985921622341 * 843545854084448424723830415207394575376259245955651760030421165563998862595072206399053602281150879974613483538941226844965313203209772113337681 := rfl
  have hBridge32 : ((-q11EdgeS003G034082P07LogY) * q11EdgeS003G034082P07LogP6) = N3.frac (524108935727428733701245661646007303655910540625500270915254992911023633648664473700481093170753662344344368531599624519073856104523983154296875) (831670096977963852121860697845034097734684326268397526187224855066361920873212331084993329208052453989170694585126432420437102481179765930526786575886731221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985921622341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-113590005435 : Int) * (-113590005435 : Int) * (972041445399509430320281 : Int) = (12902689334723329539225 : Int) * 985921622341 * 985921622341 := rfl
  have hBridge37 : (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) = N3.frac (12902689334723329539225) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G034082P07LogY ^ 2) = (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogY) := pow_two q11EdgeS003G034082P07LogY
  have hBridge39 : (q11EdgeS003G034082P07LogY ^ 2) = N3.frac (12902689334723329539225) (972041445399509430320281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 972041445399509430320281 - (12902689334723329539225 : Int) * 1) * (972041445399509430320281 : Int) = (959138756064786100781056 : Int) * 1 * 972041445399509430320281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G034082P07LogY ^ 2)) = N3.frac (959138756064786100781056) (972041445399509430320281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (831670096977963852121860697845034097734684326268397526187224855066361920873212331084993329208052453989170694585126432420437102481179765930526786575886731221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (972041445399509430320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (820630669656142676014043974555391603114581924563309831344977865295392482168110998136891417519422540585076124084928016596016281429242587618992464160144490496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (959138756064786100781056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (524108935727428733701245661646007303655910540625500270915254992911023633648664473700481093170753662344344368531599624519073856104523983154296875 : Int) * 972041445399509430320281 * (820630669656142676014043974555391603114581924563309831344977865295392482168110998136891417519422540585076124084928016596016281429242587618992464160144490496 : Int) = (524108935727428733701245661646007303655910540625500270915254992911023633648664473700481093170753662344344368531599624519073856104523983154296875 : Int) * 831670096977963852121860697845034097734684326268397526187224855066361920873212331084993329208052453989170694585126432420437102481179765930526786575886731221 * (959138756064786100781056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G034082P07LogY) * q11EdgeS003G034082P07LogP6) / ((1 : Rat) - (q11EdgeS003G034082P07LogY ^ 2))) = N3.frac (524108935727428733701245661646007303655910540625500270915254992911023633648664473700481093170753662344344368531599624519073856104523983154296875) (820630669656142676014043974555391603114581924563309831344977865295392482168110998136891417519422540585076124084928016596016281429242587618992464160144490496) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (820630669656142676014043974555391603114581924563309831344977865295392482168110998136891417519422540585076124084928016596016281429242587618992464160144490496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (410315334828071338007021987277695801557290962281654915672488932647696241084055499068445708759711270292538062042464008298008140714621293809496232080072245248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (524108935727428733701245661646007303655910540625500270915254992911023633648664473700481093170753662344344368531599624519073856104523983154296875 : Int) * (410315334828071338007021987277695801557290962281654915672488932647696241084055499068445708759711270292538062042464008298008140714621293809496232080072245248 : Int) = (524108935727428733701245661646007303655910540625500270915254992911023633648664473700481093170753662344344368531599624519073856104523983154296875 : Int) * 1 * 820630669656142676014043974555391603114581924563309831344977865295392482168110998136891417519422540585076124084928016596016281429242587618992464160144490496 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G034082P07LogY) * q11EdgeS003G034082P07LogP6) / ((1 : Rat) - (q11EdgeS003G034082P07LogY ^ 2)))) = N3.frac (524108935727428733701245661646007303655910540625500270915254992911023633648664473700481093170753662344344368531599624519073856104523983154296875) (410315334828071338007021987277695801557290962281654915672488932647696241084055499068445708759711270292538062042464008298008140714621293809496232080072245248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G034082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G034082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G034082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G034082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((872331616907 : Int) * 549755813888 - (436165808453 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G034082P07LogUp - q11EdgeS003G034082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872331616906 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (436165808453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (872331616906 : Int) = (1 : Int) * 1099511627776 * (436165808453 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G034082P07LogUp - q11EdgeS003G034082P07LogDown) / q11EdgeS003G034082P07LogDown) = N3.frac (1) (872331616906) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (65880521628358476986991874003555582097538691004916912035899911265143186684678199737516113897698475385429835036183941931769100523808057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (410315334828071338007021987277695801557290962281654915672488932647696241084055499068445708759711270292538062042464008298008140714621293809496232080072245248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15248161311539890272344237273638232221187786448208247630590462694185200826470548189778083447165665358242889211317679221197310763267240 : Int) * 410315334828071338007021987277695801557290962281654915672488932647696241084055499068445708759711270292538062042464008298008140714621293809496232080072245248 - (524108935727428733701245661646007303655910540625500270915254992911023633648664473700481093170753662344344368531599624519073856104523983154296875 : Int) * 65880521628358476986991874003555582097538691004916912035899911265143186684678199737516113897698475385429835036183941931769100523808057) * (31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096 : Int) = (-7312551236353140245874999666957709502776204962797502220982561529799044529864823685148508500663052232448702712682587284280605095914420399812565593142109562095 : Int) * 65880521628358476986991874003555582097538691004916912035899911265143186684678199737516113897698475385429835036183941931769100523808057 * 410315334828071338007021987277695801557290962281654915672488932647696241084055499068445708759711270292538062042464008298008140714621293809496232080072245248 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P07LogY) * q11EdgeS003G034082P07LogP6) / ((1 : Rat) - (q11EdgeS003G034082P07LogY ^ 2))))) = N3.frac (-7312551236353140245874999666957709502776204962797502220982561529799044529864823685148508500663052232448702712682587284280605095914420399812565593142109562095) (31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G034082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (15065327063446756852407785902205742225604726837009157422438453585563950807319771494040641581772693544638362301478256530259431283486289798417668280680448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7312551236353140245874999666957709502776204962797502220982561529799044529864823685148508500663052232448702712682587284280605095914420399812565593142109562095 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096) * (15065327063446756852407785902205742225604726837009157422438453585563950807319771494040641581772693544638362301478256530259431283486289798417668280680448000000000000000000000 : Int) = (6955592827484180167299443587497888669111141607816324768605883960097711767883402918258200003048003622225614876283411410298347701310472870978691060747017634940924527851631941 : Int) * 31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P07LogY) * q11EdgeS003G034082P07LogP6) / ((1 : Rat) - (q11EdgeS003G034082P07LogY ^ 2))))) + ((q11EdgeS003G034082P07LogK : Rat) * L2.lo)) = N3.frac (6955592827484180167299443587497888669111141607816324768605883960097711767883402918258200003048003622225614876283411410298347701310472870978691060747017634940924527851631941) (15065327063446756852407785902205742225604726837009157422438453585563950807319771494040641581772693544638362301478256530259431283486289798417668280680448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (65880521628358476986991874003555582097538691004916912035899911265143186684678199737516113897698475385429835036183941931769100523808057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (410315334828071338007021987277695801557290962281654915672488932647696241084055499068445708759711270292538062042464008298008140714621293809496232080072245248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15248161311539890272344237273638232221187786448208247630590462694185200826470548189778083447165665358242889211317679221197310763267240 : Int) * 410315334828071338007021987277695801557290962281654915672488932647696241084055499068445708759711270292538062042464008298008140714621293809496232080072245248 + (524108935727428733701245661646007303655910540625500270915254992911023633648664473700481093170753662344344368531599624519073856104523983154296875 : Int) * 65880521628358476986991874003555582097538691004916912035899911265143186684678199737516113897698475385429835036183941931769100523808057) * (31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096 : Int) = (-7312551236272427469772975641967717670882719838034491997726234488078095260956526045566614171713178144100406648681558251526738753738483025972468899736347843345 : Int) * 65880521628358476986991874003555582097538691004916912035899911265143186684678199737516113897698475385429835036183941931769100523808057 * 410315334828071338007021987277695801557290962281654915672488932647696241084055499068445708759711270292538062042464008298008140714621293809496232080072245248 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P07LogY) * q11EdgeS003G034082P07LogP6) / ((1 : Rat) - (q11EdgeS003G034082P07LogY ^ 2))))) = N3.frac (-7312551236272427469772975641967717670882719838034491997726234488078095260956526045566614171713178144100406648681558251526738753738483025972468899736347843345) (31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872331616906 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7312551236272427469772975641967717670882719838034491997726234488078095260956526045566614171713178144100406648681558251526738753738483025972468899736347843345 : Int) * 872331616906 + (1 : Int) * 31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096) * (31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096 : Int) = (-7312551236236209269985811440390309835201052789992614012451256246491983402164450273205920983597109344937062515376024538069703872812107173150313114239220947729 : Int) * 31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096 * 872331616906 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P07LogY) * q11EdgeS003G034082P07LogP6) / ((1 : Rat) - (q11EdgeS003G034082P07LogY ^ 2))))) + ((q11EdgeS003G034082P07LogUp - q11EdgeS003G034082P07LogDown) / q11EdgeS003G034082P07LogDown)) = N3.frac (-7312551236236209269985811440390309835201052789992614012451256246491983402164450273205920983597109344937062515376024538069703872812107173150313114239220947729) (31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G034082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15065327063446756852407785902205742225604726837009157422438453585563950807319771494040641581772693544638362301478256530259431283486289798417668280680448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7312551236236209269985811440390309835201052789992614012451256246491983402164450273205920983597109344937062515376024538069703872812107173150313114239220947729 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096) * (15065327063446756852407785902205742225604726837009157422438453585563950807319771494040641581772693544638362301478256530259431283486289798417668280680448000000000000000000000 : Int) = (6955592827539937201563427555922285737421732764692541077796260569615166180442509296697368993960162188195039370493206653572763029278871420679046164114782324381332857753406139 : Int) * 31594280781761493026540693020382576719911404095687428506781647813872610563472273428270319574497767812525430777269728638946626835025839623331209870165562884096 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P07LogY) * q11EdgeS003G034082P07LogP6) / ((1 : Rat) - (q11EdgeS003G034082P07LogY ^ 2))))) + ((q11EdgeS003G034082P07LogUp - q11EdgeS003G034082P07LogDown) / q11EdgeS003G034082P07LogDown)) + ((q11EdgeS003G034082P07LogK : Rat) * L2.hi)) = N3.frac (6955592827539937201563427555922285737421732764692541077796260569615166180442509296697368993960162188195039370493206653572763029278871420679046164114782324381332857753406139) (15065327063446756852407785902205742225604726837009157422438453585563950807319771494040641581772693544638362301478256530259431283486289798417668280680448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15065327063446756852407785902205742225604726837009157422438453585563950807319771494040641581772693544638362301478256530259431283486289798417668280680448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (507639506244 : Int) * 15065327063446756852407785902205742225604726837009157422438453585563950807319771494040641581772693544638362301478256530259431283486289798417668280680448000000000000000000000 ≤ (6955592827484180167299443587497888669111141607816324768605883960097711767883402918258200003048003622225614876283411410298347701310472870978691060747017634940924527851631941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1719177296855206971901599630092374415944511522597710523808703804637038574444674971013322898285572281648920520561748897878530513829219921370431266556349216512083666944393216 rfl
  have hInt115 : (6955592827484180167299443587497888669111141607816324768605883960097711767883402918258200003048003622225614876283411410298347701310472870978691060747017634940924527851631941 : Int) * 1099511627776 < ((507639506244 : Int)+1) * 15065327063446756852407785902205742225604726837009157422438453585563950807319771494040641581772693544638362301478256530259431283486289798417668280680448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13346149766591549880506186272113367809660215314411446898629749780926912232875096523027318683487121262989441780916507632380900769657069877047237014124098783487916333055606783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P07LogY) * q11EdgeS003G034082P07LogP6) / ((1 : Rat) - (q11EdgeS003G034082P07LogY ^ 2))))) + ((q11EdgeS003G034082P07LogK : Rat) * L2.lo))) = N3.frac (507639506244) 1099511627776 := root129_rdn_cert (507639506244 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15065327063446756852407785902205742225604726837009157422438453585563950807319771494040641581772693544638362301478256530259431283486289798417668280680448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((507639506249 : Int)-1) * 15065327063446756852407785902205742225604726837009157422438453585563950807319771494040641581772693544638362301478256530259431283486289798417668280680448000000000000000000000 < (6955592827539937201563427555922285737421732764692541077796260569615166180442509296697368993960162188195039370493206653572763029278871420679046164114782324381332857753406139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2763376546623398775347462590809754751325173632350975439067124499118147314760556389421572470058603177632926090963036286059593848839137476819451396993038576921446300321316863 rfl
  have hInt119 : (6955592827539937201563427555922285737421732764692541077796260569615166180442509296697368993960162188195039370493206653572763029278871420679046164114782324381332857753406139 : Int) * 1099511627776 ≤ (507639506249 : Int) * 15065327063446756852407785902205742225604726837009157422438453585563950807319771494040641581772693544638362301478256530259431283486289798417668280680448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12301950516823358077060323311395987474279553204658181983371329086445803492559215104619069111714090367005436210515220244199837434647152321598216883687409423078553699678683136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P07LogY) * q11EdgeS003G034082P07LogP6) / ((1 : Rat) - (q11EdgeS003G034082P07LogY ^ 2))))) + ((q11EdgeS003G034082P07LogUp - q11EdgeS003G034082P07LogDown) / q11EdgeS003G034082P07LogDown)) + ((q11EdgeS003G034082P07LogK : Rat) * L2.hi))) = N3.frac (507639506249) 1099511627776 := root129_rup_cert (507639506249 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G034082P07LogPositive.lo = N3.frac (126909876561) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G034082P07LogPositive.hi = N3.frac (507639506249) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (507639506244 : Int) * 274877906944 = (126909876561 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P07LogY) * q11EdgeS003G034082P07LogP6) / ((1 : Rat) - (q11EdgeS003G034082P07LogY ^ 2))))) + ((q11EdgeS003G034082P07LogK : Rat) * L2.lo))) = q11EdgeS003G034082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (507639506249 : Int) * 1099511627776 = (507639506249 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G034082P07LogY * q11EdgeS003G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P07LogY) * q11EdgeS003G034082P07LogP6) / ((1 : Rat) - (q11EdgeS003G034082P07LogY ^ 2))))) + ((q11EdgeS003G034082P07LogUp - q11EdgeS003G034082P07LogDown) / q11EdgeS003G034082P07LogDown)) + ((q11EdgeS003G034082P07LogK : Rat) * L2.hi))) = q11EdgeS003G034082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G034082P07LogValue : QI := ⟨((126909876561 : Rat) / 274877906944), ((507639506249 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082P07LogValue_exact : logI q11EdgeS003G034082P07LogArgument = q11EdgeS003G034082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082P07LogArgument q11EdgeS003G034082P07LogK q11EdgeS003G034082P07LogPositive q11EdgeS003G034082P07LogValue q11EdgeS003G034082P07LogK_exact q11EdgeS003G034082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P07LogArgument = N3.frac (42400365961412153597030009119016638841369) (26721314746020734069089631691361031640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26721314746020734069089631691361031640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26721314746020734069089631691361031640624 rfl
  have hInt7 : (0 : Int) * 26721314746020734069089631691361031640625 < (42400365961412153597030009119016638841369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42400365961412153597030009119016638841368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P07LogPositive.lo = N3.frac (126909876561) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G034082P07LogPositive.hi = N3.frac (507639506249) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G034082P07LogValue.lo = N3.frac (126909876561) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G034082P07LogValue.hi = N3.frac (507639506249) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (126909876561 : Int) * 274877906944 = (126909876561 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G034082P07LogPositive.lo = q11EdgeS003G034082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (507639506249 : Int) * 1099511627776 = (507639506249 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G034082P07LogPositive.hi = q11EdgeS003G034082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082P07AtanMagnitude : Rat := ((191016198508364339963 : Rat) / 76897190253125000000)
def q11EdgeS003G034082P07AtanReduced : Rat := ((76897190253125000000 : Rat) / 191016198508364339963)
def q11EdgeS003G034082P07AtanRatio : Rat := ((-37221818002114339963 : Rat) / 458929587269853679926)
def q11EdgeS003G034082P07AtanDown : Rat := ((-89176690359 : Rat) / 1099511627776)
def q11EdgeS003G034082P07AtanUp : Rat := ((-44588345179 : Rat) / 549755813888)
def q11EdgeS003G034082P07AtanIndex : Nat := 2
theorem q11EdgeS003G034082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082P07AtanArgument = q11EdgeS003G034082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082P07AtanArgument = N3.frac (191016198508364339963) (76897190253125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76897190253125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76897190253124999999 rfl
  have hInt5 : (0 : Int) * 76897190253125000000 ≤ (191016198508364339963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191016198508364339963 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082P07AtanMagnitude = N3.frac (191016198508364339963) (76897190253125000000) := rfl
  have hInt8 : (76897190253125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76897190253125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (191016198508364339963 : Int) * 76897190253125000000 = (191016198508364339963 : Int) * 76897190253125000000 := rfl
  have hBridge11 : q11EdgeS003G034082P07AtanArgument = q11EdgeS003G034082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082P07AtanMagnitude = q11EdgeS003G034082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G034082P07AtanMagnitude = N3.frac (191016198508364339963) (76897190253125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76897190253125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76897190253124999999 rfl
  have hInt5 : (1 : Int) * 76897190253125000000 < (191016198508364339963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114119008255239339962 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (76897190253125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (191016198508364339963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (191016198508364339963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 76897190253125000000 * (191016198508364339963 : Int) = (76897190253125000000 : Int) * 1 * (191016198508364339963 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082P07AtanMagnitude) = N3.frac (76897190253125000000) (191016198508364339963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082P07AtanReduced = N3.frac (76897190253125000000) (191016198508364339963) := rfl
  have hInt14 : (191016198508364339963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (191016198508364339963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (76897190253125000000 : Int) * 191016198508364339963 = (76897190253125000000 : Int) * 191016198508364339963 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082P07AtanMagnitude) = q11EdgeS003G034082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082P07AtanIndex_exact : atIdx q11EdgeS003G034082P07AtanReduced = q11EdgeS003G034082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G034082P07AtanReduced = N3.frac (76897190253125000000) (191016198508364339963) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (191016198508364339963 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191016198508364339962 rfl
  have hInt12 : (1 : Int) * 191016198508364339963 ≤ (76897190253125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 424161323516635660037 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (191016198508364339963 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191016198508364339962 rfl
  have hInt24 : (3 : Int) * 191016198508364339963 ≤ (76897190253125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42128926499906980111 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (191016198508364339963 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191016198508364339962 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (76897190253125000000 : Int) * 8 < (5 : Int) * 191016198508364339963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339903470516821699814 rfl
  have hBridge37 : q11EdgeS003G034082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G034082P07AtanIndex]
theorem q11EdgeS003G034082P07AtanRatio_exact : (q11EdgeS003G034082P07AtanReduced - (q11EdgeS003G034082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082P07AtanReduced * ((q11EdgeS003G034082P07AtanIndex : Rat) / 4)) = q11EdgeS003G034082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G034082P07AtanReduced = N3.frac (76897190253125000000) (191016198508364339963) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G034082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G034082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G034082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (191016198508364339963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382032397016728679926 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((76897190253125000000 : Int) * 2 - (1 : Int) * 191016198508364339963) * (382032397016728679926 : Int) = (-37221818002114339963 : Int) * 191016198508364339963 * 2 := rfl
  have hBridge16 : (q11EdgeS003G034082P07AtanReduced - ((q11EdgeS003G034082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-37221818002114339963) (382032397016728679926) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (191016198508364339963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (191016198508364339963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76897190253125000000 : Int) * (1 : Int) * (191016198508364339963 : Int) = (38448595126562500000 : Int) * 191016198508364339963 * 2 := rfl
  have hBridge22 : (q11EdgeS003G034082P07AtanReduced * ((q11EdgeS003G034082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (38448595126562500000) (191016198508364339963) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (191016198508364339963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191016198508364339963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 191016198508364339963 + (38448595126562500000 : Int) * 1) * (191016198508364339963 : Int) = (229464793634926839963 : Int) * 1 * 191016198508364339963 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082P07AtanReduced * ((q11EdgeS003G034082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (229464793634926839963) (191016198508364339963) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (382032397016728679926 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (191016198508364339963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (458929587269853679926 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (229464793634926839963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-37221818002114339963 : Int) * 191016198508364339963 * (458929587269853679926 : Int) = (-37221818002114339963 : Int) * 382032397016728679926 * (229464793634926839963 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082P07AtanReduced - ((q11EdgeS003G034082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P07AtanReduced * ((q11EdgeS003G034082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-37221818002114339963) (458929587269853679926) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082P07AtanRatio = N3.frac (-37221818002114339963) (458929587269853679926) := rfl
  have hInt35 : (458929587269853679926 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (458929587269853679926 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-37221818002114339963 : Int) * 458929587269853679926 = (-37221818002114339963 : Int) * 458929587269853679926 := rfl
  have hBridge38 : ((q11EdgeS003G034082P07AtanReduced - ((q11EdgeS003G034082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P07AtanReduced * ((q11EdgeS003G034082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082P07AtanDown_exact : rdn q11EdgeS003G034082P07AtanRatio = q11EdgeS003G034082P07AtanDown := by
  have hBridge1 : q11EdgeS003G034082P07AtanRatio = N3.frac (-37221818002114339963) (458929587269853679926) := rfl
  have hInt2 : 0 < (458929587269853679926 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-89176690359 : Int) * 458929587269853679926 ≤ (-37221818002114339963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260651647607618421146 rfl
  have hInt4 : (-37221818002114339963 : Int) * 1099511627776 < ((-89176690359 : Int)+1) * 458929587269853679926 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198277939662235258779 rfl
  have hBridge5 : (rdn q11EdgeS003G034082P07AtanRatio) = N3.frac (-89176690359) 1099511627776 := root129_rdn_cert (-89176690359 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-89176690359 : Int) * 1099511627776 = (-89176690359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082P07AtanRatio) = q11EdgeS003G034082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082P07AtanUp_exact : rup q11EdgeS003G034082P07AtanRatio = q11EdgeS003G034082P07AtanUp := by
  have hBridge1 : q11EdgeS003G034082P07AtanRatio = N3.frac (-37221818002114339963) (458929587269853679926) := rfl
  have hInt2 : 0 < (458929587269853679926 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-89176690358 : Int)-1) * 458929587269853679926 < (-37221818002114339963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260651647607618421145 rfl
  have hInt4 : (-37221818002114339963 : Int) * 1099511627776 ≤ (-89176690358 : Int) * 458929587269853679926 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198277939662235258780 rfl
  have hBridge5 : (rup q11EdgeS003G034082P07AtanRatio) = N3.frac (-89176690358) 1099511627776 := root129_rup_cert (-89176690358 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P07AtanUp = N3.frac (-44588345179) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-89176690358 : Int) * 549755813888 = (-44588345179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082P07AtanRatio) = q11EdgeS003G034082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082P07AtanH0 : Rat := ((991994845573543421388936329445142902399981536128796260706415181643120265134744655060661807605473157647254639993794387601837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G034082P07AtanH1 : Rat := ((819124442540581198639896193672860932409675124155078905606813210703584981436366085192791062495220649 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G034082P07AtanH2 : Rat := ((135411235845225261592734502563134311970437213894685650755981063885408187277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G034082P07AtanH3 : Rat := ((15994707927468941266324971299378294058610356731495 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G034082P07AtanH4 : Rat := ((13226611676830456249828007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G034082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P07AtanP1 : Rat := ((7952482103384963548881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G034082P07AtanP2 : Rat := ((63241971604658134074715233287453054076352161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G034082P07AtanP3 : Rat := ((502930647368823856489707983144106156410691507984789114437293481841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G034082P07AtanP4 : Rat := ((3999546972444385725745964336362984507030654969513577300636909296159265723729040489369921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G034082P07AtanP5 : Rat := ((31806325720011491443251897553790131605817515829456075331343857258907796169841307709074490819052648743774608401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G034082P07AtanP6 : Rat := ((252939236062824250682839006723401516514822936972920193576110624905911095633143585970031507770629260423303566045572547008624996749281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G034082P07AtanH6_exact : hsum (-q11EdgeS003G034082P07AtanDown ^ 2) 6 0 = q11EdgeS003G034082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89176690359 : Int) * (-89176690359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7952482103384963548881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07AtanDown ^ 2) = (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) := pow_two q11EdgeS003G034082P07AtanDown
  have hBridge8 : (q11EdgeS003G034082P07AtanDown ^ 2) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P07AtanDown ^ 2)) = N3.frac (-7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082P07AtanH5_exact : hsum (-q11EdgeS003G034082P07AtanDown ^ 2) 5 1 = q11EdgeS003G034082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89176690359 : Int) * (-89176690359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7952482103384963548881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07AtanDown ^ 2) = (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) := pow_two q11EdgeS003G034082P07AtanDown
  have hBridge8 : (q11EdgeS003G034082P07AtanDown ^ 2) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P07AtanDown ^ 2)) = N3.frac (-7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7952482103384963548881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH6)) = q11EdgeS003G034082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P07AtanDown ^ 2) 5 0 q11EdgeS003G034082P07AtanH6 q11EdgeS003G034082P07AtanH5 q11EdgeS003G034082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_835ab3e6c8c544df : q11EdgeS003G034082P07AtanH4 = N3.frac (13226611676830456249828007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P07AtanH4_exact : hsum (-q11EdgeS003G034082P07AtanDown ^ 2) 4 2 = q11EdgeS003G034082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89176690359 : Int) * (-89176690359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7952482103384963548881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07AtanDown ^ 2) = (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) := pow_two q11EdgeS003G034082P07AtanDown
  have hBridge8 : (q11EdgeS003G034082P07AtanDown ^ 2) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P07AtanDown ^ 2)) = N3.frac (-7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P07AtanH4 = N3.frac (13226611676830456249828007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_835ab3e6c8c544df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7952482103384963548881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7952482103384963548881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH5) = N3.frac (-7952482103384963548881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7952482103384963548881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13226611676830456249828007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH5)) = N3.frac (13226611676830456249828007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13226611676830456249828007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13226611676830456249828007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH5)) = q11EdgeS003G034082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P07AtanDown ^ 2) 4 1 q11EdgeS003G034082P07AtanH5 q11EdgeS003G034082P07AtanH4 q11EdgeS003G034082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1d904e0151d70413 : q11EdgeS003G034082P07AtanH3 = N3.frac (15994707927468941266324971299378294058610356731495) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P07AtanH3_exact : hsum (-q11EdgeS003G034082P07AtanDown ^ 2) 3 3 = q11EdgeS003G034082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89176690359 : Int) * (-89176690359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7952482103384963548881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07AtanDown ^ 2) = (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) := pow_two q11EdgeS003G034082P07AtanDown
  have hBridge8 : (q11EdgeS003G034082P07AtanDown ^ 2) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P07AtanDown ^ 2)) = N3.frac (-7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P07AtanH3 = N3.frac (15994707927468941266324971299378294058610356731495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1d904e0151d70413
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P07AtanH4 = N3.frac (13226611676830456249828007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_835ab3e6c8c544df
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7952482103384963548881 : Int) * (13226611676830456249828007 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11687154738712976273651694357259879657843034463 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH4) = N3.frac (-11687154738712976273651694357259879657843034463) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11687154738712976273651694357259879657843034463 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15994707927468941266324971299378294058610356731495 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH4)) = N3.frac (15994707927468941266324971299378294058610356731495) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15994707927468941266324971299378294058610356731495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15994707927468941266324971299378294058610356731495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH4)) = q11EdgeS003G034082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P07AtanDown ^ 2) 3 2 q11EdgeS003G034082P07AtanH4 q11EdgeS003G034082P07AtanH3 q11EdgeS003G034082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_01fcd05d1b049556 : q11EdgeS003G034082P07AtanH2 = N3.frac (135411235845225261592734502563134311970437213894685650755981063885408187277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P07AtanH2_exact : hsum (-q11EdgeS003G034082P07AtanDown ^ 2) 2 4 = q11EdgeS003G034082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89176690359 : Int) * (-89176690359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7952482103384963548881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07AtanDown ^ 2) = (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) := pow_two q11EdgeS003G034082P07AtanDown
  have hBridge8 : (q11EdgeS003G034082P07AtanDown ^ 2) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P07AtanDown ^ 2)) = N3.frac (-7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P07AtanH2 = N3.frac (135411235845225261592734502563134311970437213894685650755981063885408187277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01fcd05d1b049556
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P07AtanH3 = N3.frac (15994707927468941266324971299378294058610356731495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1d904e0151d70413
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7952482103384963548881 : Int) * (15994707927468941266324971299378294058610356731495 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-127197628542066357035880998814082749655809232947401803876522722824707095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH3) = N3.frac (-127197628542066357035880998814082749655809232947401803876522722824707095) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-127197628542066357035880998814082749655809232947401803876522722824707095 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135411235845225261592734502563134311970437213894685650755981063885408187277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH3)) = N3.frac (135411235845225261592734502563134311970437213894685650755981063885408187277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135411235845225261592734502563134311970437213894685650755981063885408187277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135411235845225261592734502563134311970437213894685650755981063885408187277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH3)) = q11EdgeS003G034082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P07AtanDown ^ 2) 2 3 q11EdgeS003G034082P07AtanH3 q11EdgeS003G034082P07AtanH2 q11EdgeS003G034082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c41784995127d83d : q11EdgeS003G034082P07AtanH1 = N3.frac (819124442540581198639896193672860932409675124155078905606813210703584981436366085192791062495220649) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P07AtanH1_exact : hsum (-q11EdgeS003G034082P07AtanDown ^ 2) 1 5 = q11EdgeS003G034082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89176690359 : Int) * (-89176690359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7952482103384963548881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07AtanDown ^ 2) = (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) := pow_two q11EdgeS003G034082P07AtanDown
  have hBridge8 : (q11EdgeS003G034082P07AtanDown ^ 2) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P07AtanDown ^ 2)) = N3.frac (-7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P07AtanH1 = N3.frac (819124442540581198639896193672860932409675124155078905606813210703584981436366085192791062495220649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c41784995127d83d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P07AtanH2 = N3.frac (135411235845225261592734502563134311970437213894685650755981063885408187277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01fcd05d1b049556
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7952482103384963548881 : Int) * (135411235845225261592734502563134311970437213894685650755981063885408187277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1076855429656394360729054400805543904122038984077470274265936102656537663060175522016446991787037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH2) = N3.frac (-1076855429656394360729054400805543904122038984077470274265936102656537663060175522016446991787037) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1076855429656394360729054400805543904122038984077470274265936102656537663060175522016446991787037 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819124442540581198639896193672860932409675124155078905606813210703584981436366085192791062495220649 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH2)) = N3.frac (819124442540581198639896193672860932409675124155078905606813210703584981436366085192791062495220649) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819124442540581198639896193672860932409675124155078905606813210703584981436366085192791062495220649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819124442540581198639896193672860932409675124155078905606813210703584981436366085192791062495220649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH2)) = q11EdgeS003G034082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P07AtanDown ^ 2) 1 4 q11EdgeS003G034082P07AtanH2 q11EdgeS003G034082P07AtanH1 q11EdgeS003G034082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b7ba7c915b8f31fb : q11EdgeS003G034082P07AtanH0 = N3.frac (991994845573543421388936329445142902399981536128796260706415181643120265134744655060661807605473157647254639993794387601837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P07AtanH0_exact : hsum (-q11EdgeS003G034082P07AtanDown ^ 2) 0 6 = q11EdgeS003G034082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89176690359 : Int) * (-89176690359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7952482103384963548881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P07AtanDown ^ 2) = (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) := pow_two q11EdgeS003G034082P07AtanDown
  have hBridge8 : (q11EdgeS003G034082P07AtanDown ^ 2) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P07AtanDown ^ 2)) = N3.frac (-7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P07AtanH0 = N3.frac (991994845573543421388936329445142902399981536128796260706415181643120265134744655060661807605473157647254639993794387601837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7ba7c915b8f31fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P07AtanH1 = N3.frac (819124442540581198639896193672860932409675124155078905606813210703584981436366085192791062495220649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c41784995127d83d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7952482103384963548881 : Int) * (819124442540581198639896193672860932409675124155078905606813210703584981436366085192791062495220649 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2171357489916385628592551776016669216955194110454791733388670625029069341739204871751653407379907455568081215713397347923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH1) = N3.frac (-2171357489916385628592551776016669216955194110454791733388670625029069341739204871751653407379907455568081215713397347923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2171357489916385628592551776016669216955194110454791733388670625029069341739204871751653407379907455568081215713397347923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991994845573543421388936329445142902399981536128796260706415181643120265134744655060661807605473157647254639993794387601837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH1)) = N3.frac (991994845573543421388936329445142902399981536128796260706415181643120265134744655060661807605473157647254639993794387601837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991994845573543421388936329445142902399981536128796260706415181643120265134744655060661807605473157647254639993794387601837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991994845573543421388936329445142902399981536128796260706415181643120265134744655060661807605473157647254639993794387601837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P07AtanDown ^ 2)) * q11EdgeS003G034082P07AtanH1)) = q11EdgeS003G034082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P07AtanDown ^ 2) 0 5 q11EdgeS003G034082P07AtanH1 q11EdgeS003G034082P07AtanH0 q11EdgeS003G034082P07AtanH1_exact hBridge33
theorem q11EdgeS003G034082P07AtanP0_exact : (q11EdgeS003G034082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G034082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b5bf784c457c685d : q11EdgeS003G034082P07AtanP1 = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P07AtanP1_exact : (q11EdgeS003G034082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G034082P07AtanP1 = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5bf784c457c685d
  have hBridge2 : q11EdgeS003G034082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89176690359 : Int) * (-89176690359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7952482103384963548881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P07AtanDown ^ 2) = (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) := pow_two q11EdgeS003G034082P07AtanDown
  have hBridge10 : (q11EdgeS003G034082P07AtanDown ^ 2) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7952482103384963548881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7952482103384963548881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P07AtanP0 * (q11EdgeS003G034082P07AtanDown ^ 2)) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7952482103384963548881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7952482103384963548881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P07AtanP0 * (q11EdgeS003G034082P07AtanDown ^ 2)) = q11EdgeS003G034082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P07AtanDown ^ 2) 0 q11EdgeS003G034082P07AtanP0 q11EdgeS003G034082P07AtanP1 q11EdgeS003G034082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f557a917f1a243ac : q11EdgeS003G034082P07AtanP2 = N3.frac (63241971604658134074715233287453054076352161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P07AtanP2_exact : (q11EdgeS003G034082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G034082P07AtanP2 = N3.frac (63241971604658134074715233287453054076352161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f557a917f1a243ac
  have hBridge2 : q11EdgeS003G034082P07AtanP1 = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5bf784c457c685d
  have hBridge3 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89176690359 : Int) * (-89176690359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7952482103384963548881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P07AtanDown ^ 2) = (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) := pow_two q11EdgeS003G034082P07AtanDown
  have hBridge10 : (q11EdgeS003G034082P07AtanDown ^ 2) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7952482103384963548881 : Int) * (7952482103384963548881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (63241971604658134074715233287453054076352161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P07AtanP1 * (q11EdgeS003G034082P07AtanDown ^ 2)) = N3.frac (63241971604658134074715233287453054076352161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63241971604658134074715233287453054076352161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (63241971604658134074715233287453054076352161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P07AtanP1 * (q11EdgeS003G034082P07AtanDown ^ 2)) = q11EdgeS003G034082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P07AtanDown ^ 2) 1 q11EdgeS003G034082P07AtanP1 q11EdgeS003G034082P07AtanP2 q11EdgeS003G034082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_43da883abd4880d4 : q11EdgeS003G034082P07AtanP3 = N3.frac (502930647368823856489707983144106156410691507984789114437293481841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P07AtanP3_exact : (q11EdgeS003G034082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G034082P07AtanP3 = N3.frac (502930647368823856489707983144106156410691507984789114437293481841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_43da883abd4880d4
  have hBridge2 : q11EdgeS003G034082P07AtanP2 = N3.frac (63241971604658134074715233287453054076352161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f557a917f1a243ac
  have hBridge3 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89176690359 : Int) * (-89176690359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7952482103384963548881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P07AtanDown ^ 2) = (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) := pow_two q11EdgeS003G034082P07AtanDown
  have hBridge10 : (q11EdgeS003G034082P07AtanDown ^ 2) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63241971604658134074715233287453054076352161 : Int) * (7952482103384963548881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (502930647368823856489707983144106156410691507984789114437293481841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P07AtanP2 * (q11EdgeS003G034082P07AtanDown ^ 2)) = N3.frac (502930647368823856489707983144106156410691507984789114437293481841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (502930647368823856489707983144106156410691507984789114437293481841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (502930647368823856489707983144106156410691507984789114437293481841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P07AtanP2 * (q11EdgeS003G034082P07AtanDown ^ 2)) = q11EdgeS003G034082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P07AtanDown ^ 2) 2 q11EdgeS003G034082P07AtanP2 q11EdgeS003G034082P07AtanP3 q11EdgeS003G034082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dc41bdbb6fd69db3 : q11EdgeS003G034082P07AtanP4 = N3.frac (3999546972444385725745964336362984507030654969513577300636909296159265723729040489369921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P07AtanP4_exact : (q11EdgeS003G034082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G034082P07AtanP4 = N3.frac (3999546972444385725745964336362984507030654969513577300636909296159265723729040489369921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc41bdbb6fd69db3
  have hBridge2 : q11EdgeS003G034082P07AtanP3 = N3.frac (502930647368823856489707983144106156410691507984789114437293481841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_43da883abd4880d4
  have hBridge3 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89176690359 : Int) * (-89176690359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7952482103384963548881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P07AtanDown ^ 2) = (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) := pow_two q11EdgeS003G034082P07AtanDown
  have hBridge10 : (q11EdgeS003G034082P07AtanDown ^ 2) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (502930647368823856489707983144106156410691507984789114437293481841 : Int) * (7952482103384963548881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3999546972444385725745964336362984507030654969513577300636909296159265723729040489369921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P07AtanP3 * (q11EdgeS003G034082P07AtanDown ^ 2)) = N3.frac (3999546972444385725745964336362984507030654969513577300636909296159265723729040489369921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3999546972444385725745964336362984507030654969513577300636909296159265723729040489369921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3999546972444385725745964336362984507030654969513577300636909296159265723729040489369921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P07AtanP3 * (q11EdgeS003G034082P07AtanDown ^ 2)) = q11EdgeS003G034082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P07AtanDown ^ 2) 3 q11EdgeS003G034082P07AtanP3 q11EdgeS003G034082P07AtanP4 q11EdgeS003G034082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1d462b7b6783de0f : q11EdgeS003G034082P07AtanP5 = N3.frac (31806325720011491443251897553790131605817515829456075331343857258907796169841307709074490819052648743774608401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P07AtanP5_exact : (q11EdgeS003G034082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G034082P07AtanP5 = N3.frac (31806325720011491443251897553790131605817515829456075331343857258907796169841307709074490819052648743774608401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d462b7b6783de0f
  have hBridge2 : q11EdgeS003G034082P07AtanP4 = N3.frac (3999546972444385725745964336362984507030654969513577300636909296159265723729040489369921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc41bdbb6fd69db3
  have hBridge3 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89176690359 : Int) * (-89176690359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7952482103384963548881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P07AtanDown ^ 2) = (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) := pow_two q11EdgeS003G034082P07AtanDown
  have hBridge10 : (q11EdgeS003G034082P07AtanDown ^ 2) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3999546972444385725745964336362984507030654969513577300636909296159265723729040489369921 : Int) * (7952482103384963548881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (31806325720011491443251897553790131605817515829456075331343857258907796169841307709074490819052648743774608401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P07AtanP4 * (q11EdgeS003G034082P07AtanDown ^ 2)) = N3.frac (31806325720011491443251897553790131605817515829456075331343857258907796169841307709074490819052648743774608401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31806325720011491443251897553790131605817515829456075331343857258907796169841307709074490819052648743774608401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (31806325720011491443251897553790131605817515829456075331343857258907796169841307709074490819052648743774608401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P07AtanP4 * (q11EdgeS003G034082P07AtanDown ^ 2)) = q11EdgeS003G034082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P07AtanDown ^ 2) 4 q11EdgeS003G034082P07AtanP4 q11EdgeS003G034082P07AtanP5 q11EdgeS003G034082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dd2c440bec111e1e : q11EdgeS003G034082P07AtanP6 = N3.frac (252939236062824250682839006723401516514822936972920193576110624905911095633143585970031507770629260423303566045572547008624996749281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P07AtanP6_exact : (q11EdgeS003G034082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G034082P07AtanP6 = N3.frac (252939236062824250682839006723401516514822936972920193576110624905911095633143585970031507770629260423303566045572547008624996749281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dd2c440bec111e1e
  have hBridge2 : q11EdgeS003G034082P07AtanP5 = N3.frac (31806325720011491443251897553790131605817515829456075331343857258907796169841307709074490819052648743774608401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d462b7b6783de0f
  have hBridge3 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89176690359 : Int) * (-89176690359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7952482103384963548881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P07AtanDown ^ 2) = (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanDown) := pow_two q11EdgeS003G034082P07AtanDown
  have hBridge10 : (q11EdgeS003G034082P07AtanDown ^ 2) = N3.frac (7952482103384963548881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31806325720011491443251897553790131605817515829456075331343857258907796169841307709074490819052648743774608401 : Int) * (7952482103384963548881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (252939236062824250682839006723401516514822936972920193576110624905911095633143585970031507770629260423303566045572547008624996749281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P07AtanP5 * (q11EdgeS003G034082P07AtanDown ^ 2)) = N3.frac (252939236062824250682839006723401516514822936972920193576110624905911095633143585970031507770629260423303566045572547008624996749281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252939236062824250682839006723401516514822936972920193576110624905911095633143585970031507770629260423303566045572547008624996749281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (252939236062824250682839006723401516514822936972920193576110624905911095633143585970031507770629260423303566045572547008624996749281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P07AtanP5 * (q11EdgeS003G034082P07AtanDown ^ 2)) = q11EdgeS003G034082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P07AtanDown ^ 2) 5 q11EdgeS003G034082P07AtanP5 q11EdgeS003G034082P07AtanP6 q11EdgeS003G034082P07AtanP5_exact hBridge19
def q11EdgeS003G034082P07AtanSeries : QI := ⟨((-1390284788964333177574301139655019998779891134615178716254334991387374903862122912868833396048336987281452279860918109297181876951635295052768549022928593234519 : Rat) / (5005 * 2 ^ 520)), ((-1390284788948691457741340405843909986253894769934834928040086019068134495807463418707031743472014501210374612358140632838078864776630834409754868484735091856809 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G034082P07AtanShifted : QI := ⟨((627020824630152287812288537999591927815685336465070183742015165744797306225125170930950727049103929093751832488695727098836668235415001506650277336800587279984954843482368857 : Rat) / (477313995361328125 * 2 ^ 520)), ((125404164926328799692167712214854963614470276739540468303969167299614235526367905641733920479873411862861892472080209233605027742585122064373489196782930724255104190929264059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G034082P07AtanPositive : QI := ⟨((389293012372793354307231590626598335428406008014502344093537106626443923455514353305123989469012973725730925883427637308844510378742257833562150180519623590044560692007313989 : Rat) / (95462799072265625 * 2 ^ 520)), ((1946465061865458482192899636203934662428404094521454945123938350605716258319968060451999397520830696922807642694889080766681116298251117060728485734218262487629324211492934823 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G034082P07AtanValue : QI := ⟨((653152404261 : Rat) / 549755813888), ((326576202131 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_37ea63ce694621d7 : q11EdgeS003G034082P07AtanSeries.lo = N3.frac (-1390284788964333177574301139655019998779891134615178716254334991387374903862122912868833396048336987281452279860918109297181876951635295052768549022928593234519) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca33c09f7fb54500 : q11EdgeS003G034082P07AtanSeries.hi = N3.frac (-1390284788948691457741340405843909986253894769934834928040086019068134495807463418707031743472014501210374612358140632838078864776630834409754868484735091856809) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P07AtanSeries_exact : atser q11EdgeS003G034082P07AtanRatio = q11EdgeS003G034082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082P07AtanRatio q11EdgeS003G034082P07AtanDown q11EdgeS003G034082P07AtanUp q11EdgeS003G034082P07AtanH0 q11EdgeS003G034082P07AtanP6 q11EdgeS003G034082P07AtanSeries
    q11EdgeS003G034082P07AtanDown_exact q11EdgeS003G034082P07AtanUp_exact q11EdgeS003G034082P07AtanH0_exact q11EdgeS003G034082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P07AtanDown = N3.frac (-89176690359) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082P07AtanUp = N3.frac (-44588345179) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G034082P07AtanH0 = N3.frac (991994845573543421388936329445142902399981536128796260706415181643120265134744655060661807605473157647254639993794387601837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7ba7c915b8f31fb
  have hBridge7 : q11EdgeS003G034082P07AtanP6 = N3.frac (252939236062824250682839006723401516514822936972920193576110624905911095633143585970031507770629260423303566045572547008624996749281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dd2c440bec111e1e
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-89176690359 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89176690358 rfl
  have hBridge11 : q11EdgeS003G034082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-89176690359 : Int) * (991994845573543421388936329445142902399981536128796260706415181643120265134744655060661807605473157647254639993794387601837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-88462817181435903451642632759295522883829711414674835684413025258285276726519107516874900378450511013195219977152619784681046728589483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanH0) = N3.frac (-88462817181435903451642632759295522883829711414674835684413025258285276726519107516874900378450511013195219977152619784681046728589483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G034082P07AtanDown) = N3.frac (89176690359) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-89176690359) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (89176690359 : Int) * (252939236062824250682839006723401516514822936972920193576110624905911095633143585970031507770629260423303566045572547008624996749281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22556283934016484474179728417619896197473389884145076870555158096764427284059282623836396421935307951354115377106529107459123037458013292881879 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G034082P07AtanDown) * q11EdgeS003G034082P07AtanP6) = N3.frac (22556283934016484474179728417619896197473389884145076870555158096764427284059282623836396421935307951354115377106529107459123037458013292881879) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (22556283934016484474179728417619896197473389884145076870555158096764427284059282623836396421935307951354115377106529107459123037458013292881879 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (22556283934016484474179728417619896197473389884145076870555158096764427284059282623836396421935307951354115377106529107459123037458013292881879 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G034082P07AtanDown) * q11EdgeS003G034082P07AtanP6) / (13 : Rat)) = N3.frac (22556283934016484474179728417619896197473389884145076870555158096764427284059282623836396421935307951354115377106529107459123037458013292881879) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-88462817181435903451642632759295522883829711414674835684413025258285276726519107516874900378450511013195219977152619784681046728589483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (22556283934016484474179728417619896197473389884145076870555158096764427284059282623836396421935307951354115377106529107459123037458013292881879 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1390284788964333177574301139655019998779891134615178716254334991387374903862122912868833396048336987281452279860918109297181876951635295052768549022928593234519 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanH0) - (((-q11EdgeS003G034082P07AtanDown) * q11EdgeS003G034082P07AtanP6) / (13 : Rat))) = N3.frac (-1390284788964333177574301139655019998779891134615178716254334991387374903862122912868833396048336987281452279860918109297181876951635295052768549022928593234519) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-88462817181435903451642632759295522883829711414674835684413025258285276726519107516874900378450511013195219977152619784681046728589483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (22556283934016484474179728417619896197473389884145076870555158096764427284059282623836396421935307951354115377106529107459123037458013292881879 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1390284788964315809235671946961974880389009567295106661744124199678184576390388404259824670400716633256207389673795566628341504924222551528029706352693074187689 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanH0) + (((-q11EdgeS003G034082P07AtanDown) * q11EdgeS003G034082P07AtanP6) / (13 : Rat))) = N3.frac (-1390284788964315809235671946961974880389009567295106661744124199678184576390388404259824670400716633256207389673795566628341504924222551528029706352693074187689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-44588345179 : Int) * 1099511627776 - (-89176690359 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G034082P07AtanUp - q11EdgeS003G034082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1390284788964315809235671946961974880389009567295106661744124199678184576390388404259824670400716633256207389673795566628341504924222551528029706352693074187689 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1390284788948691457741340405843909986253894769934834928040086019068134495807463418707031743472014501210374612358140632838078864776630834409754868484735091856809 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanH0) + (((-q11EdgeS003G034082P07AtanDown) * q11EdgeS003G034082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P07AtanUp - q11EdgeS003G034082P07AtanDown)) = N3.frac (-1390284788948691457741340405843909986253894769934834928040086019068134495807463418707031743472014501210374612358140632838078864776630834409754868484735091856809) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G034082P07AtanSeries.lo = N3.frac (-1390284788964333177574301139655019998779891134615178716254334991387374903862122912868833396048336987281452279860918109297181876951635295052768549022928593234519) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37ea63ce694621d7
  have hBridge53 : q11EdgeS003G034082P07AtanSeries.hi = N3.frac (-1390284788948691457741340405843909986253894769934834928040086019068134495807463418707031743472014501210374612358140632838078864776630834409754868484735091856809) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca33c09f7fb54500
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1390284788964333177574301139655019998779891134615178716254334991387374903862122912868833396048336987281452279860918109297181876951635295052768549022928593234519 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1390284788964333177574301139655019998779891134615178716254334991387374903862122912868833396048336987281452279860918109297181876951635295052768549022928593234519 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanH0) - (((-q11EdgeS003G034082P07AtanDown) * q11EdgeS003G034082P07AtanP6) / (13 : Rat))) = q11EdgeS003G034082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1390284788948691457741340405843909986253894769934834928040086019068134495807463418707031743472014501210374612358140632838078864776630834409754868484735091856809 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1390284788948691457741340405843909986253894769934834928040086019068134495807463418707031743472014501210374612358140632838078864776630834409754868484735091856809 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G034082P07AtanDown * q11EdgeS003G034082P07AtanH0) + (((-q11EdgeS003G034082P07AtanDown) * q11EdgeS003G034082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P07AtanUp - q11EdgeS003G034082P07AtanDown)) = q11EdgeS003G034082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_44c573cb963a0e64 : q11EdgeS003G034082P07AtanShifted.lo = N3.frac (627020824630152287812288537999591927815685336465070183742015165744797306225125170930950727049103929093751832488695727098836668235415001506650277336800587279984954843482368857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b2521cac90755f4 : q11EdgeS003G034082P07AtanShifted.hi = N3.frac (125404164926328799692167712214854963614470276739540468303969167299614235526367905641733920479873411862861892472080209233605027742585122064373489196782930724255104190929264059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P07AtanShifted_exact : atanS q11EdgeS003G034082P07AtanReduced = q11EdgeS003G034082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082P07AtanReduced q11EdgeS003G034082P07AtanRatio q11EdgeS003G034082P07AtanIndex q11EdgeS003G034082P07AtanSeries q11EdgeS003G034082P07AtanShifted
    q11EdgeS003G034082P07AtanIndex_exact q11EdgeS003G034082P07AtanRatio_exact q11EdgeS003G034082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G034082P07AtanSeries.lo = N3.frac (-1390284788964333177574301139655019998779891134615178716254334991387374903862122912868833396048336987281452279860918109297181876951635295052768549022928593234519) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37ea63ce694621d7
  have hBridge9 : q11EdgeS003G034082P07AtanSeries.hi = N3.frac (-1390284788948691457741340405843909986253894769934834928040086019068134495807463418707031743472014501210374612358140632838078864776630834409754868484735091856809) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca33c09f7fb54500
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1390284788964333177574301139655019998779891134615178716254334991387374903862122912868833396048336987281452279860918109297181876951635295052768549022928593234519 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (627020824630152287812288537999591927815685336465070183742015165744797306225125170930950727049103929093751832488695727098836668235415001506650277336800587279984954843482368857 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G034082P07AtanSeries.lo) = N3.frac (627020824630152287812288537999591927815685336465070183742015165744797306225125170930950727049103929093751832488695727098836668235415001506650277336800587279984954843482368857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1390284788948691457741340405843909986253894769934834928040086019068134495807463418707031743472014501210374612358140632838078864776630834409754868484735091856809 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (125404164926328799692167712214854963614470276739540468303969167299614235526367905641733920479873411862861892472080209233605027742585122064373489196782930724255104190929264059 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G034082P07AtanSeries.hi) = N3.frac (125404164926328799692167712214854963614470276739540468303969167299614235526367905641733920479873411862861892472080209233605027742585122064373489196782930724255104190929264059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G034082P07AtanShifted.lo = N3.frac (627020824630152287812288537999591927815685336465070183742015165744797306225125170930950727049103929093751832488695727098836668235415001506650277336800587279984954843482368857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44c573cb963a0e64
  have hBridge21 : q11EdgeS003G034082P07AtanShifted.hi = N3.frac (125404164926328799692167712214854963614470276739540468303969167299614235526367905641733920479873411862861892472080209233605027742585122064373489196782930724255104190929264059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b2521cac90755f4
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (627020824630152287812288537999591927815685336465070183742015165744797306225125170930950727049103929093751832488695727098836668235415001506650277336800587279984954843482368857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (627020824630152287812288537999591927815685336465070183742015165744797306225125170930950727049103929093751832488695727098836668235415001506650277336800587279984954843482368857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G034082P07AtanSeries.lo) = q11EdgeS003G034082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (125404164926328799692167712214854963614470276739540468303969167299614235526367905641733920479873411862861892472080209233605027742585122064373489196782930724255104190929264059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (125404164926328799692167712214854963614470276739540468303969167299614235526367905641733920479873411862861892472080209233605027742585122064373489196782930724255104190929264059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G034082P07AtanSeries.hi) = q11EdgeS003G034082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G034082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7da5c5c278713d1c : q11EdgeS003G034082P07AtanPositive.lo = N3.frac (389293012372793354307231590626598335428406008014502344093537106626443923455514353305123989469012973725730925883427637308844510378742257833562150180519623590044560692007313989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ca89d1a95fcc097 : q11EdgeS003G034082P07AtanPositive.hi = N3.frac (1946465061865458482192899636203934662428404094521454945123938350605716258319968060451999397520830696922807642694889080766681116298251117060728485734218262487629324211492934823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P07AtanPositive_exact : atanP q11EdgeS003G034082P07AtanMagnitude = q11EdgeS003G034082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082P07AtanMagnitude q11EdgeS003G034082P07AtanReduced q11EdgeS003G034082P07AtanShifted q11EdgeS003G034082P07AtanPositive
    q11EdgeS003G034082P07AtanReduced_exact q11EdgeS003G034082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P07AtanMagnitude = N3.frac (191016198508364339963) (76897190253125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76897190253125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76897190253124999999 rfl
  have hInt7 : (1 : Int) * 76897190253125000000 < (191016198508364339963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114119008255239339962 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082P07AtanShifted.lo = N3.frac (627020824630152287812288537999591927815685336465070183742015165744797306225125170930950727049103929093751832488695727098836668235415001506650277336800587279984954843482368857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44c573cb963a0e64
  have hBridge24 : q11EdgeS003G034082P07AtanShifted.hi = N3.frac (125404164926328799692167712214854963614470276739540468303969167299614235526367905641733920479873411862861892472080209233605027742585122064373489196782930724255104190929264059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b2521cac90755f4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (125404164926328799692167712214854963614470276739540468303969167299614235526367905641733920479873411862861892472080209233605027742585122064373489196782930724255104190929264059 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (389293012372793354307231590626598335428406008014502344093537106626443923455514353305123989469012973725730925883427637308844510378742257833562150180519623590044560692007313989 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P07AtanShifted.hi) = N3.frac (389293012372793354307231590626598335428406008014502344093537106626443923455514353305123989469012973725730925883427637308844510378742257833562150180519623590044560692007313989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (627020824630152287812288537999591927815685336465070183742015165744797306225125170930950727049103929093751832488695727098836668235415001506650277336800587279984954843482368857 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1946465061865458482192899636203934662428404094521454945123938350605716258319968060451999397520830696922807642694889080766681116298251117060728485734218262487629324211492934823 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P07AtanShifted.lo) = N3.frac (1946465061865458482192899636203934662428404094521454945123938350605716258319968060451999397520830696922807642694889080766681116298251117060728485734218262487629324211492934823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082P07AtanPositive.lo = N3.frac (389293012372793354307231590626598335428406008014502344093537106626443923455514353305123989469012973725730925883427637308844510378742257833562150180519623590044560692007313989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7da5c5c278713d1c
  have hBridge46 : q11EdgeS003G034082P07AtanPositive.hi = N3.frac (1946465061865458482192899636203934662428404094521454945123938350605716258319968060451999397520830696922807642694889080766681116298251117060728485734218262487629324211492934823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ca89d1a95fcc097
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (389293012372793354307231590626598335428406008014502344093537106626443923455514353305123989469012973725730925883427637308844510378742257833562150180519623590044560692007313989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (389293012372793354307231590626598335428406008014502344093537106626443923455514353305123989469012973725730925883427637308844510378742257833562150180519623590044560692007313989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P07AtanShifted.hi) = q11EdgeS003G034082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1946465061865458482192899636203934662428404094521454945123938350605716258319968060451999397520830696922807642694889080766681116298251117060728485734218262487629324211492934823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1946465061865458482192899636203934662428404094521454945123938350605716258319968060451999397520830696922807642694889080766681116298251117060728485734218262487629324211492934823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P07AtanShifted.lo) = q11EdgeS003G034082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082P07AtanValue_exact : atanI q11EdgeS003G034082P07AtanArgument = q11EdgeS003G034082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082P07AtanArgument q11EdgeS003G034082P07AtanMagnitude q11EdgeS003G034082P07AtanPositive q11EdgeS003G034082P07AtanValue
    q11EdgeS003G034082P07AtanMagnitude_exact q11EdgeS003G034082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P07AtanArgument = N3.frac (191016198508364339963) (76897190253125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76897190253125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76897190253124999999 rfl
  have hInt7 : (0 : Int) * 76897190253125000000 ≤ (191016198508364339963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191016198508364339963 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P07AtanPositive.lo = N3.frac (389293012372793354307231590626598335428406008014502344093537106626443923455514353305123989469012973725730925883427637308844510378742257833562150180519623590044560692007313989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7da5c5c278713d1c
  have hBridge10 : q11EdgeS003G034082P07AtanPositive.hi = N3.frac (1946465061865458482192899636203934662428404094521454945123938350605716258319968060451999397520830696922807642694889080766681116298251117060728485734218262487629324211492934823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ca89d1a95fcc097
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1306304808522 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (389293012372793354307231590626598335428406008014502344093537106626443923455514353305123989469012973725730925883427637308844510378742257833562150180519623590044560692007313989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 157702174729616287123901436347595187251758403892325199391170837006310548953019889079887541326695713596769615960273660124602133240955409588962585862330407643786796942925758464 rfl
  have hInt13 : (389293012372793354307231590626598335428406008014502344093537106626443923455514353305123989469012973725730925883427637308844510378742257833562150180519623590044560692007313989 : Int) * 1099511627776 < ((1306304808522 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 169964225120787514064418852304847487885127464916585586036106628940112444067088033863927794915127292534034141120895102983420514139287718255675599749366129956213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS003G034082P07AtanPositive.lo) = N3.frac (1306304808522) 1099511627776 := root129_rdn_cert (1306304808522 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1306304808524 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1946465061865458482192899636203934662428404094521454945123938350605716258319968060451999397520830696922807642694889080766681116298251117060728485734218262487629324211492934823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 790332086760916371360329977985716680544782300220065466689974386292956342327771399672536200525460509565056205170534490230615760068428255495020396889407503089444454360204443647 rfl
  have hInt17 : (1946465061865458482192899636203934662428404094521454945123938350605716258319968060451999397520830696922807642694889080766681116298251117060728485734218262487629324211492934823 : Int) * 1099511627776 ≤ (1306304808524 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 847999912491102634581271465276496695139647043824488460446412943439158622772768215046540480683654521088962580235309325309497476832787383728170531169075184910555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS003G034082P07AtanPositive.hi) = N3.frac (1306304808524) 1099511627776 := root129_rup_cert (1306304808524 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082P07AtanValue.lo = N3.frac (653152404261) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G034082P07AtanValue.hi = N3.frac (326576202131) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1306304808522 : Int) * 549755813888 = (653152404261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082P07AtanPositive.lo) = q11EdgeS003G034082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1306304808524 : Int) * 274877906944 = (326576202131 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082P07AtanPositive.hi) = q11EdgeS003G034082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082P07 : EV := ⟨⟨((-373713616547 : Rat) / 1099511627776), ((-186856808271 : Rat) / 549755813888)⟩, ⟨((126909876561 : Rat) / 549755813888), ((507639506249 : Rat) / 2199023255552)⟩, ⟨((653152404261 : Rat) / 549755813888), ((326576202131 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G034082P07AtU_exact : edge q11EdgeS003G034082P07U q11EdgeS003G034082Y = q11EdgeS003G034082P07 := by
  refine q11Edge082_exact q11EdgeS003G034082P07U q11EdgeS003G034082Y q11EdgeS003G034082P07LogArgument q11EdgeS003G034082P07AtanArgument q11EdgeS003G034082P07LogValue q11EdgeS003G034082P07AtanValue q11EdgeS003G034082P07
    q11EdgeS003G034082P07LogArgument_exact q11EdgeS003G034082P07AtanArgument_exact q11EdgeS003G034082P07LogValue_exact q11EdgeS003G034082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P07U = N3.frac (191016198508364339963) (163466555435724325625) := rfl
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
  have hInt17 : 0 < (163466555435724325625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163466555435724325624 rfl
  have hInt18 : (0 : Int) * 163466555435724325625 ≤ (191016198508364339963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191016198508364339963 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082P07LogValue.lo = N3.frac (126909876561) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G034082P07LogValue.hi = N3.frac (507639506249) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (126909876561 : Int) * (549755813888 : Int) = (126909876561 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P07LogValue.lo) = N3.frac (126909876561) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (507639506249 : Int) * (2199023255552 : Int) = (507639506249 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P07LogValue.hi) = N3.frac (507639506249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082P07AtanValue.lo = N3.frac (653152404261) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G034082P07AtanValue.hi = N3.frac (326576202131) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((126909876561 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-422845937327 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P07LogValue.lo) - (1 : Rat)) = N3.frac (-422845937327) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (163466555435724325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5286275836884382182633635840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (191016198508364339963 : Int) * (-422845937327 : Int) * (5286275836884382182633635840000 : Int) = (-4751201382524095210663318794053 : Int) * 163466555435724325625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P07LogValue.lo) - (1 : Rat))) = N3.frac (-4751201382524095210663318794053) (5286275836884382182633635840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (653152404261 : Int) * (2246667230675862427619295232 : Int) = (1255639617368603222964140625 : Int) * 261546488697158921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082P07AtanValue.lo) = N3.frac (1255639617368603222964140625) (2246667230675862427619295232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5286275836884382182633635840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (89866689227034497104771809280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4751201382524095210663318794053 : Int) * 2246667230675862427619295232 + (1255639617368603222964140625 : Int) * 5286275836884382182633635840000) * (89866689227034497104771809280000 : Int) = (-30544838808165489662710794498901 : Int) * 5286275836884382182633635840000 * 2246667230675862427619295232 := rfl
  have hBridge57 : ((q11EdgeS003G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P07AtanValue.lo)) = N3.frac (-30544838808165489662710794498901) (89866689227034497104771809280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((507639506249 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1691383749303 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1691383749303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (163466555435724325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (359466756908137988419087237120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (191016198508364339963 : Int) * (-1691383749303 : Int) * (359466756908137988419087237120000 : Int) = (-323081694010683393332563856295789 : Int) * 163466555435724325625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P07LogValue.hi) - (1 : Rat))) = N3.frac (-323081694010683393332563856295789) (359466756908137988419087237120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1123333615337931213809647616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (326576202131 : Int) * (1123333615337931213809647616 : Int) = (627819808685262826360234375 : Int) * 261546488697158921 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082P07AtanValue.hi) = N3.frac (627819808685262826360234375) (1123333615337931213809647616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (359466756908137988419087237120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1123333615337931213809647616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (9715317754273999687002357760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-323081694010683393332563856295789 : Int) * 1123333615337931213809647616 + (627819808685262826360234375 : Int) * 359466756908137988419087237120000) * (9715317754273999687002357760000 : Int) = (-3302144735983764564791590710697 : Int) * 359466756908137988419087237120000 * 1123333615337931213809647616 := rfl
  have hBridge77 : ((q11EdgeS003G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P07AtanValue.hi)) = N3.frac (-3302144735983764564791590710697) (9715317754273999687002357760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (89866689227034497104771809280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-373713616547 : Int) * 89866689227034497104771809280000 ≤ (-30544838808165489662710794498901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18812537518426748988471403085824 rfl
  have hInt80 : (-30544838808165489662710794498901 : Int) * 1099511627776 < ((-373713616547 : Int)+1) * 89866689227034497104771809280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71054151708607748116300406194175 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P07AtanValue.lo))) = N3.frac (-373713616547) 1099511627776 := root129_rdn_cert (-373713616547 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (9715317754273999687002357760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-373713616542 : Int)-1) * 9715317754273999687002357760000 < (-3302144735983764564791590710697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 694681040951028542721258160127 rfl
  have hInt84 : (-3302144735983764564791590710697 : Int) * 1099511627776 ≤ (-373713616542 : Int) * 9715317754273999687002357760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9020636713322971144281099599872 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P07AtanValue.hi))) = N3.frac (-373713616542) 1099511627776 := root129_rup_cert (-373713616542 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082P07.g.lo = N3.frac (-373713616547) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-373713616547 : Int) * 1099511627776 = (-373713616547 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P07AtanValue.lo))) = q11EdgeS003G034082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082P07.g.hi = N3.frac (-186856808271) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-373713616542 : Int) * 549755813888 = (-186856808271 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P07AtanValue.hi))) = q11EdgeS003G034082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082P07.l.lo = N3.frac (126909876561) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (126909876561 : Int) * 549755813888 = (126909876561 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P07LogValue.lo) = q11EdgeS003G034082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082P07.l.hi = N3.frac (507639506249) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (507639506249 : Int) * 2199023255552 = (507639506249 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P07LogValue.hi) = q11EdgeS003G034082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082P07.a.lo = N3.frac (653152404261) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (653152404261 : Int) * 549755813888 = (653152404261 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G034082P07AtanValue.lo = q11EdgeS003G034082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082P07.a.hi = N3.frac (326576202131) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (326576202131 : Int) * 274877906944 = (326576202131 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G034082P07AtanValue.hi = q11EdgeS003G034082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082P07_exact : edge (q11EdgeS003G034082X - pinnedEdge 7) q11EdgeS003G034082Y = q11EdgeS003G034082P07 := by
  rw [q11EdgeS003G034082P07U_exact]
  exact q11EdgeS003G034082P07AtU_exact

end Li2Lean.P0.Q11Data
end
