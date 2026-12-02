/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G025.Coordinates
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
def q11EdgeS002G025082P03U : Rat := ((2220377538967399564719 : Rat) / 1258220408968782811250)
def q11EdgeS002G025082P03LogArgument : Rat := ((4983962223892418398077107931462510669548961 : Rat) / 1583118597545571073007264115373453126562500)
def q11EdgeS002G025082P03AtanArgument : Rat := ((740125846322466521573 : Rat) / 77377723137500000000)
theorem q11EdgeS002G025082P03U_exact : q11EdgeS002G025082X - pinnedEdge 3 = q11EdgeS002G025082P03U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1258220408968782811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 32 - (20 : Int) * 5032881635875131245000) * (1258220408968782811250 : Int) = (2220377538967399564719 : Int) * 5032881635875131245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G025082X - pinnedEdge 3) = N3.frac (2220377538967399564719) (1258220408968782811250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082P03U = N3.frac (2220377538967399564719) (1258220408968782811250) := rfl
  have hInt9 : (1258220408968782811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1258220408968782811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2220377538967399564719 : Int) * 1258220408968782811250 = (2220377538967399564719 : Int) * 1258220408968782811250 := rfl
  have hBridge12 : (q11EdgeS002G025082X - pinnedEdge 3) = q11EdgeS002G025082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082P03LogArgument_exact : q11EdgeS002G025082P03U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082P03LogArgument := by
  have hBridge1 : q11EdgeS002G025082P03U = N3.frac (2220377538967399564719) (1258220408968782811250) := rfl
  have hInt2 : (1258220408968782811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1258220408968782811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1583118597545571073007264115373453126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220377538967399564719 : Int) * (2220377538967399564719 : Int) * (1583118597545571073007264115373453126562500 : Int) = (4930076415550925972481951681462510669548961 : Int) * 1258220408968782811250 * 1258220408968782811250 := rfl
  have hBridge6 : (q11EdgeS002G025082P03U * q11EdgeS002G025082P03U) = N3.frac (4930076415550925972481951681462510669548961) (1583118597545571073007264115373453126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03U ^ 2) = (q11EdgeS002G025082P03U * q11EdgeS002G025082P03U) := pow_two q11EdgeS002G025082P03U
  have hBridge8 : (q11EdgeS002G025082P03U ^ 2) = N3.frac (4930076415550925972481951681462510669548961) (1583118597545571073007264115373453126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt10 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (810945570000000 : Int) * (810945570000000 : Int) * (19320682336896044826083580287161 : Int) = (657632717502624900000000000000 : Int) * 4395529812991381 * 4395529812991381 := rfl
  have hBridge14 : (q11EdgeS002G025082Y * q11EdgeS002G025082Y) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G025082Y ^ 2) = (q11EdgeS002G025082Y * q11EdgeS002G025082Y) := pow_two q11EdgeS002G025082Y
  have hBridge16 : (q11EdgeS002G025082Y ^ 2) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := hBridge15.trans hBridge14
  have hInt17 : (1583118597545571073007264115373453126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1583118597545571073007264115373453126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4930076415550925972481951681462510669548961 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 1583118597545571073007264115373453126562500) * (1583118597545571073007264115373453126562500 : Int) = (4983962223892418398077107931462510669548961 : Int) * 1583118597545571073007264115373453126562500 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082P03U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (4983962223892418398077107931462510669548961) (1583118597545571073007264115373453126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082P03LogArgument = N3.frac (4983962223892418398077107931462510669548961) (1583118597545571073007264115373453126562500) := rfl
  have hInt23 : (1583118597545571073007264115373453126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1583118597545571073007264115373453126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4983962223892418398077107931462510669548961 : Int) * 1583118597545571073007264115373453126562500 = (4983962223892418398077107931462510669548961 : Int) * 1583118597545571073007264115373453126562500 := rfl
  have hBridge26 : ((q11EdgeS002G025082P03U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082P03AtanArgument_exact : q11EdgeS002G025082P03U / q11EdgeS002G025082Y = q11EdgeS002G025082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G025082P03U = N3.frac (2220377538967399564719) (1258220408968782811250) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (1258220408968782811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (77377723137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2220377538967399564719 : Int) * 4395529812991381 * (77377723137500000000 : Int) = (740125846322466521573 : Int) * 1258220408968782811250 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082P03U / q11EdgeS002G025082Y) = N3.frac (740125846322466521573) (77377723137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082P03AtanArgument = N3.frac (740125846322466521573) (77377723137500000000) := rfl
  have hInt10 : (77377723137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77377723137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (740125846322466521573 : Int) * 77377723137500000000 = (740125846322466521573 : Int) * 77377723137500000000 := rfl
  have hBridge13 : (q11EdgeS002G025082P03U / q11EdgeS002G025082Y) = q11EdgeS002G025082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082P03LogK : Int := 2
def q11EdgeS002G025082P03LogDown : Rat := ((432684293683 : Rat) / 549755813888)
def q11EdgeS002G025082P03LogUp : Rat := ((865368587367 : Rat) / 1099511627776)
def q11EdgeS002G025082P03LogY : Rat := ((-117071520205 : Rat) / 982440107571)
theorem q11EdgeS002G025082P03LogK_exact : logRed q11EdgeS002G025082P03LogArgument = q11EdgeS002G025082P03LogK := by
  have hBridge1 : q11EdgeS002G025082P03LogArgument = N3.frac (4983962223892418398077107931462510669548961) (1583118597545571073007264115373453126562500) := rfl
  have hInt2 : (1583118597545571073007264115373453126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (411996329104389651836879544201328241544141 : Int) * 4983962223892418398077107931462510669548961 + (-1297043786752381244236130265504007116327851 : Int) * 1583118597545571073007264115373453126562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082P03LogArgument.num = (4983962223892418398077107931462510669548961 : Int) ∧ q11EdgeS002G025082P03LogArgument.den = (1583118597545571073007264115373453126562500 : Nat) := N3.canonical hInt2 (411996329104389651836879544201328241544141) (-1297043786752381244236130265504007116327851) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4983962223892418398077107931462510669548961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4983962223892418398077107931462510669548961 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4983962223892418398077107931462510669548961 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1583118597545571073007264115373453126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1583118597545571073007264115373453126562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1583118597545571073007264115373453126562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1583118597545571073007264115373453126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3166237195091142146014528230746906253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4983962223892418398077107931462510669548961 : Int) * 1 * (3166237195091142146014528230746906253125000 : Int) = (4983962223892418398077107931462510669548961 : Int) * 1583118597545571073007264115373453126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082P03LogArgument / pow2z (1 : Int)) = N3.frac (4983962223892418398077107931462510669548961) (3166237195091142146014528230746906253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3166237195091142146014528230746906253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3166237195091142146014528230746906253124999 rfl
  have hInt41 : (4 : Int) * 3166237195091142146014528230746906253125000 < (4983962223892418398077107931462510669548961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2286937891312686610173210871399906996146882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G025082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G025082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4983962223892418398077107931462510669548961 : Int) - (Nat.log2 1583118597545571073007264115373453126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G025082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G025082P03LogDown_exact : rdn (q11EdgeS002G025082P03LogArgument / pow2z q11EdgeS002G025082P03LogK) = q11EdgeS002G025082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G025082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P03LogArgument = N3.frac (4983962223892418398077107931462510669548961) (1583118597545571073007264115373453126562500) := rfl
  have hInt10 : (1583118597545571073007264115373453126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4983962223892418398077107931462510669548961 : Int) * 1 * (6332474390182284292029056461493812506250000 : Int) = (4983962223892418398077107931462510669548961 : Int) * 1583118597545571073007264115373453126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P03LogArgument / pow2z q11EdgeS002G025082P03LogK) = N3.frac (4983962223892418398077107931462510669548961) (6332474390182284292029056461493812506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6332474390182284292029056461493812506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (865368587366 : Int) * 6332474390182284292029056461493812506250000 ≤ (4983962223892418398077107931462510669548961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2630254542815286176030247912319198802040736 rfl
  have hInt18 : (4983962223892418398077107931462510669548961 : Int) * 1099511627776 < ((865368587366 : Int)+1) * 6332474390182284292029056461493812506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3702219847366998115998808549174613704209263 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082P03LogArgument / pow2z q11EdgeS002G025082P03LogK)) = N3.frac (865368587366) 1099511627776 := root129_rdn_cert (865368587366 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P03LogDown = N3.frac (432684293683) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865368587366 : Int) * 549755813888 = (432684293683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082P03LogArgument / pow2z q11EdgeS002G025082P03LogK)) = q11EdgeS002G025082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P03LogUp_exact : rup (q11EdgeS002G025082P03LogArgument / pow2z q11EdgeS002G025082P03LogK) = q11EdgeS002G025082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G025082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P03LogArgument = N3.frac (4983962223892418398077107931462510669548961) (1583118597545571073007264115373453126562500) := rfl
  have hInt10 : (1583118597545571073007264115373453126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4983962223892418398077107931462510669548961 : Int) * 1 * (6332474390182284292029056461493812506250000 : Int) = (4983962223892418398077107931462510669548961 : Int) * 1583118597545571073007264115373453126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P03LogArgument / pow2z q11EdgeS002G025082P03LogK) = N3.frac (4983962223892418398077107931462510669548961) (6332474390182284292029056461493812506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6332474390182284292029056461493812506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((865368587367 : Int)-1) * 6332474390182284292029056461493812506250000 < (4983962223892418398077107931462510669548961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2630254542815286176030247912319198802040735 rfl
  have hInt18 : (4983962223892418398077107931462510669548961 : Int) * 1099511627776 ≤ (865368587367 : Int) * 6332474390182284292029056461493812506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3702219847366998115998808549174613704209264 rfl
  have hBridge19 : (rup (q11EdgeS002G025082P03LogArgument / pow2z q11EdgeS002G025082P03LogK)) = N3.frac (865368587367) 1099511627776 := root129_rup_cert (865368587367 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P03LogUp = N3.frac (865368587367) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865368587367 : Int) * 1099511627776 = (865368587367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082P03LogArgument / pow2z q11EdgeS002G025082P03LogK)) = q11EdgeS002G025082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P03LogY_exact : logCoordinate q11EdgeS002G025082P03LogDown = q11EdgeS002G025082P03LogY := by
  have hBridge1 : q11EdgeS002G025082P03LogDown = N3.frac (432684293683) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((432684293683 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-117071520205 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082P03LogDown - (1 : Rat)) = N3.frac (-117071520205) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((432684293683 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (982440107571 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082P03LogDown + (1 : Rat)) = N3.frac (982440107571) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-117071520205 : Int) * 549755813888 * (982440107571 : Int) = (-117071520205 : Int) * 549755813888 * (982440107571 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082P03LogDown - (1 : Rat)) / (q11EdgeS002G025082P03LogDown + (1 : Rat))) = N3.frac (-117071520205) (982440107571) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082P03LogDown = ((q11EdgeS002G025082P03LogDown - (1 : Rat)) / (q11EdgeS002G025082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082P03LogDown = N3.frac (-117071520205) (982440107571) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hInt23 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-117071520205 : Int) * 982440107571 = (-117071520205 : Int) * 982440107571 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082P03LogDown = q11EdgeS002G025082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082P03LogH0 : Rat := ((21602237717573104120364352871755512173641211993255020938179494243678310225451913694359298229059664063212424455867919926484 : Rat) / 21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159)
def q11EdgeS002G025082P03LogH1 : Rat := ((7488917523105259784824665207029571322238950787901299460292372427872553621265178244412411862647653 : Rat) / 22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199)
def q11EdgeS002G025082P03LogH2 : Rat := ((23315112273915429962012841641330791100463445374383368544828392509596095264 : Rat) / 115392073870100724470328911117279311763426886794121173277744924170313378195)
def q11EdgeS002G025082P03LogH3 : Rat := ((3453990595689394252128643014042856040507211664397 : Rat) / 23910783459062333995077234197085576421092699136479)
def q11EdgeS002G025082P03LogH4 : Rat := ((397793551192343928736988 : Rat) / 3539024738201766188906817)
def q11EdgeS002G025082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P03LogP1 : Rat := ((13705740843109723242025 : Rat) / 965188564964118051520041)
def q11EdgeS002G025082P03LogP2 : Rat := ((187847332058486027288308872243990476726100625 : Rat) / 931588965937493532275736397289048431990624641681)
def q11EdgeS002G025082P03LogP3 : Rat := ((2574586851263186427229391250540965207010140432119939943511378765625 : Rat) / 899159017169616034833731774939838792961767949045100051514895513015428921)
def q11EdgeS002G025082P03LogP4 : Rat := ((35286620161491112374196648273893738228737355373257807823753751037519850762517117625390625 : Rat) / 867858001456488484732788852985504071252998838936046228236247963573308685470997685727609642505761)
def q11EdgeS002G025082P03LogP5 : Rat := ((483629271162647757012753235469131309887056288987868790312445131829956115388186937965909009387213003832041015625 : Rat) / 837646619018415594422082978868239160172669594370790638087724997121419089629703912617052173892925454222136897690149456201)
def q11EdgeS002G025082P03LogP6 : Rat := ((6628497454697288830882185244232202973916098406152287163521696244086745254142805821392333313800372763997641229262453960682148681640625 : Rat) / 808486938157429863325841641665859077301200337158374893407617505846890750232342989440038422362338512599956850469357463571371675386900997603224241)
theorem q11EdgeS002G025082P03LogH6_exact : hsum (q11EdgeS002G025082P03LogY ^ 2) 6 0 = q11EdgeS002G025082P03LogH6 := by
  have hBridge1 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hInt2 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117071520205 : Int) * (-117071520205 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 982440107571 * 982440107571 := rfl
  have hBridge6 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03LogY ^ 2) = (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) := pow_two q11EdgeS002G025082P03LogY
  have hBridge8 : (q11EdgeS002G025082P03LogY ^ 2) = N3.frac (13705740843109723242025) (965188564964118051520041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082P03LogH5_exact : hsum (q11EdgeS002G025082P03LogY ^ 2) 5 1 = q11EdgeS002G025082P03LogH5 := by
  have hBridge1 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hInt2 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117071520205 : Int) * (-117071520205 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 982440107571 * 982440107571 := rfl
  have hBridge6 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03LogY ^ 2) = (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) := pow_two q11EdgeS002G025082P03LogY
  have hBridge8 : (q11EdgeS002G025082P03LogY ^ 2) = N3.frac (13705740843109723242025) (965188564964118051520041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13705740843109723242025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 965188564964118051520041 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH6)) = q11EdgeS002G025082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P03LogY ^ 2) 5 0 q11EdgeS002G025082P03LogH6 q11EdgeS002G025082P03LogH5 q11EdgeS002G025082P03LogH6_exact hBridge32
theorem q11EdgeS002G025082P03LogH4_exact : hsum (q11EdgeS002G025082P03LogY ^ 2) 4 2 = q11EdgeS002G025082P03LogH4 := by
  have hBridge1 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hInt2 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117071520205 : Int) * (-117071520205 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 982440107571 * 982440107571 := rfl
  have hBridge6 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03LogY ^ 2) = (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) := pow_two q11EdgeS002G025082P03LogY
  have hBridge8 : (q11EdgeS002G025082P03LogY ^ 2) = N3.frac (13705740843109723242025) (965188564964118051520041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P03LogH4 = N3.frac (397793551192343928736988) (3539024738201766188906817) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10617074214605298566720451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13705740843109723242025 : Int) * (1 : Int) * (10617074214605298566720451 : Int) = (13705740843109723242025 : Int) * 965188564964118051520041 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH5) = N3.frac (13705740843109723242025) (10617074214605298566720451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10617074214605298566720451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3539024738201766188906817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10617074214605298566720451 + (13705740843109723242025 : Int) * 9) * (3539024738201766188906817 : Int) = (397793551192343928736988 : Int) * 9 * 10617074214605298566720451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH5)) = N3.frac (397793551192343928736988) (3539024738201766188906817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3539024738201766188906817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3539024738201766188906817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (397793551192343928736988 : Int) * 3539024738201766188906817 = (397793551192343928736988 : Int) * 3539024738201766188906817 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH5)) = q11EdgeS002G025082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P03LogY ^ 2) 4 1 q11EdgeS002G025082P03LogH5 q11EdgeS002G025082P03LogH4 q11EdgeS002G025082P03LogH5_exact hBridge32
theorem q11EdgeS002G025082P03LogH3_exact : hsum (q11EdgeS002G025082P03LogY ^ 2) 3 3 = q11EdgeS002G025082P03LogH3 := by
  have hBridge1 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hInt2 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117071520205 : Int) * (-117071520205 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 982440107571 * 982440107571 := rfl
  have hBridge6 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03LogY ^ 2) = (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) := pow_two q11EdgeS002G025082P03LogY
  have hBridge8 : (q11EdgeS002G025082P03LogY ^ 2) = N3.frac (13705740843109723242025) (965188564964118051520041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P03LogH3 = N3.frac (3453990595689394252128643014042856040507211664397) (23910783459062333995077234197085576421092699136479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P03LogH4 = N3.frac (397793551192343928736988) (3539024738201766188906817) := rfl
  have hInt19 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3539024738201766188906817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3415826208437476285011033456726510917298957019497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13705740843109723242025 : Int) * (397793551192343928736988 : Int) * (3415826208437476285011033456726510917298957019497 : Int) = (5452055321702566731087079616620731886893520700 : Int) * 965188564964118051520041 * 3539024738201766188906817 := rfl
  have hBridge23 : ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH4) = N3.frac (5452055321702566731087079616620731886893520700) (3415826208437476285011033456726510917298957019497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3415826208437476285011033456726510917298957019497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23910783459062333995077234197085576421092699136479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3415826208437476285011033456726510917298957019497 + (5452055321702566731087079616620731886893520700 : Int) * 7) * (23910783459062333995077234197085576421092699136479 : Int) = (3453990595689394252128643014042856040507211664397 : Int) * 7 * 3415826208437476285011033456726510917298957019497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH4)) = N3.frac (3453990595689394252128643014042856040507211664397) (23910783459062333995077234197085576421092699136479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23910783459062333995077234197085576421092699136479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23910783459062333995077234197085576421092699136479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3453990595689394252128643014042856040507211664397 : Int) * 23910783459062333995077234197085576421092699136479 = (3453990595689394252128643014042856040507211664397 : Int) * 23910783459062333995077234197085576421092699136479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH4)) = q11EdgeS002G025082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P03LogY ^ 2) 3 2 q11EdgeS002G025082P03LogH4 q11EdgeS002G025082P03LogH3 q11EdgeS002G025082P03LogH4_exact hBridge32
theorem q11EdgeS002G025082P03LogH2_exact : hsum (q11EdgeS002G025082P03LogY ^ 2) 2 4 = q11EdgeS002G025082P03LogH2 := by
  have hBridge1 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hInt2 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117071520205 : Int) * (-117071520205 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 982440107571 * 982440107571 := rfl
  have hBridge6 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03LogY ^ 2) = (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) := pow_two q11EdgeS002G025082P03LogY
  have hBridge8 : (q11EdgeS002G025082P03LogY ^ 2) = N3.frac (13705740843109723242025) (965188564964118051520041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P03LogH2 = N3.frac (23315112273915429962012841641330791100463445374383368544828392509596095264) (115392073870100724470328911117279311763426886794121173277744924170313378195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P03LogH3 = N3.frac (3453990595689394252128643014042856040507211664397) (23910783459062333995077234197085576421092699136479) := rfl
  have hInt19 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23910783459062333995077234197085576421092699136479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23078414774020144894065782223455862352685377358824234655548984834062675639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13705740843109723242025 : Int) * (3453990595689394252128643014042856040507211664397 : Int) * (23078414774020144894065782223455862352685377358824234655548984834062675639 : Int) = (47339499979057013589411883574985749555613603111826777855881535106683925 : Int) * 965188564964118051520041 * 23910783459062333995077234197085576421092699136479 := rfl
  have hBridge23 : ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH3) = N3.frac (47339499979057013589411883574985749555613603111826777855881535106683925) (23078414774020144894065782223455862352685377358824234655548984834062675639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23078414774020144894065782223455862352685377358824234655548984834062675639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115392073870100724470328911117279311763426886794121173277744924170313378195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23078414774020144894065782223455862352685377358824234655548984834062675639 + (47339499979057013589411883574985749555613603111826777855881535106683925 : Int) * 5) * (115392073870100724470328911117279311763426886794121173277744924170313378195 : Int) = (23315112273915429962012841641330791100463445374383368544828392509596095264 : Int) * 5 * 23078414774020144894065782223455862352685377358824234655548984834062675639 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH3)) = N3.frac (23315112273915429962012841641330791100463445374383368544828392509596095264) (115392073870100724470328911117279311763426886794121173277744924170313378195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115392073870100724470328911117279311763426886794121173277744924170313378195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115392073870100724470328911117279311763426886794121173277744924170313378195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23315112273915429962012841641330791100463445374383368544828392509596095264 : Int) * 115392073870100724470328911117279311763426886794121173277744924170313378195 = (23315112273915429962012841641330791100463445374383368544828392509596095264 : Int) * 115392073870100724470328911117279311763426886794121173277744924170313378195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH3)) = q11EdgeS002G025082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P03LogY ^ 2) 2 3 q11EdgeS002G025082P03LogH3 q11EdgeS002G025082P03LogH2 q11EdgeS002G025082P03LogH3_exact hBridge32
theorem q11EdgeS002G025082P03LogH1_exact : hsum (q11EdgeS002G025082P03LogY ^ 2) 1 5 = q11EdgeS002G025082P03LogH1 := by
  have hBridge1 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hInt2 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117071520205 : Int) * (-117071520205 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 982440107571 * 982440107571 := rfl
  have hBridge6 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03LogY ^ 2) = (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) := pow_two q11EdgeS002G025082P03LogY
  have hBridge8 : (q11EdgeS002G025082P03LogY ^ 2) = N3.frac (13705740843109723242025) (965188564964118051520041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P03LogH1 = N3.frac (7488917523105259784824665207029571322238950787901299460292372427872553621265178244412411862647653) (22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P03LogH2 = N3.frac (23315112273915429962012841641330791100463445374383368544828392509596095264) (115392073870100724470328911117279311763426886794121173277744924170313378195) := rfl
  have hInt19 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115392073870100724470328911117279311763426886794121173277744924170313378195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13705740843109723242025 : Int) * (23315112273915429962012841641330791100463445374383368544828392509596095264 : Int) * (22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199 : Int) = (63910177310858304333027242598036490407738499226237285382250961745357090013309155409529365653920 : Int) * 965188564964118051520041 * 115392073870100724470328911117279311763426886794121173277744924170313378195 := rfl
  have hBridge23 : ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH2) = N3.frac (63910177310858304333027242598036490407738499226237285382250961745357090013309155409529365653920) (22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199 + (63910177310858304333027242598036490407738499226237285382250961745357090013309155409529365653920 : Int) * 3) * (22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199 : Int) = (7488917523105259784824665207029571322238950787901299460292372427872553621265178244412411862647653 : Int) * 3 * 22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH2)) = N3.frac (7488917523105259784824665207029571322238950787901299460292372427872553621265178244412411862647653) (22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7488917523105259784824665207029571322238950787901299460292372427872553621265178244412411862647653 : Int) * 22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199 = (7488917523105259784824665207029571322238950787901299460292372427872553621265178244412411862647653 : Int) * 22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH2)) = q11EdgeS002G025082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P03LogY ^ 2) 1 4 q11EdgeS002G025082P03LogH2 q11EdgeS002G025082P03LogH1 q11EdgeS002G025082P03LogH2_exact hBridge32
theorem q11EdgeS002G025082P03LogH0_exact : hsum (q11EdgeS002G025082P03LogY ^ 2) 0 6 = q11EdgeS002G025082P03LogH0 := by
  have hBridge1 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hInt2 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117071520205 : Int) * (-117071520205 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 982440107571 * 982440107571 := rfl
  have hBridge6 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03LogY ^ 2) = (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) := pow_two q11EdgeS002G025082P03LogY
  have hBridge8 : (q11EdgeS002G025082P03LogY ^ 2) = N3.frac (13705740843109723242025) (965188564964118051520041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P03LogH0 = N3.frac (21602237717573104120364352871755512173641211993255020938179494243678310225451913694359298229059664063212424455867919926484) (21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P03LogH1 = N3.frac (7488917523105259784824665207029571322238950787901299460292372427872553621265178244412411862647653) (22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199) := rfl
  have hInt19 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13705740843109723242025 : Int) * (7488917523105259784824665207029571322238950787901299460292372427872553621265178244412411862647653 : Int) * (21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159 : Int) = (102641162767103863530889747470707062542692404404727893927885984228553591622846603854959099141244071510910748487417217325 : Int) * 965188564964118051520041 * 22275022037383204441474913893294604495493636866025186524730364398381589593755607267008647490981199 := rfl
  have hBridge23 : ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH1) = N3.frac (102641162767103863530889747470707062542692404404727893927885984228553591622846603854959099141244071510910748487417217325) (21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159 + (102641162767103863530889747470707062542692404404727893927885984228553591622846603854959099141244071510910748487417217325 : Int) * 1) * (21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159 : Int) = (21602237717573104120364352871755512173641211993255020938179494243678310225451913694359298229059664063212424455867919926484 : Int) * 1 * 21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH1)) = N3.frac (21602237717573104120364352871755512173641211993255020938179494243678310225451913694359298229059664063212424455867919926484) (21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21602237717573104120364352871755512173641211993255020938179494243678310225451913694359298229059664063212424455867919926484 : Int) * 21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159 = (21602237717573104120364352871755512173641211993255020938179494243678310225451913694359298229059664063212424455867919926484 : Int) * 21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P03LogY ^ 2) * q11EdgeS002G025082P03LogH1)) = q11EdgeS002G025082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P03LogY ^ 2) 0 5 q11EdgeS002G025082P03LogH1 q11EdgeS002G025082P03LogH0 q11EdgeS002G025082P03LogH1_exact hBridge32
theorem q11EdgeS002G025082P03LogP0_exact : (q11EdgeS002G025082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P03LogP0 := by
  have hBridge1 : q11EdgeS002G025082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082P03LogP1_exact : (q11EdgeS002G025082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P03LogP1 := by
  have hBridge1 : q11EdgeS002G025082P03LogP1 = N3.frac (13705740843109723242025) (965188564964118051520041) := rfl
  have hBridge2 : q11EdgeS002G025082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hInt4 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117071520205 : Int) * (-117071520205 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 982440107571 * 982440107571 := rfl
  have hBridge8 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P03LogY ^ 2) = (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) := pow_two q11EdgeS002G025082P03LogY
  have hBridge10 : (q11EdgeS002G025082P03LogY ^ 2) = N3.frac (13705740843109723242025) (965188564964118051520041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13705740843109723242025 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 1 * 965188564964118051520041 := rfl
  have hBridge15 : (q11EdgeS002G025082P03LogP0 * (q11EdgeS002G025082P03LogY ^ 2)) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13705740843109723242025 : Int) * 965188564964118051520041 = (13705740843109723242025 : Int) * 965188564964118051520041 := rfl
  have hBridge19 : (q11EdgeS002G025082P03LogP0 * (q11EdgeS002G025082P03LogY ^ 2)) = q11EdgeS002G025082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P03LogY ^ 2) 0 q11EdgeS002G025082P03LogP0 q11EdgeS002G025082P03LogP1 q11EdgeS002G025082P03LogP0_exact hBridge19
theorem q11EdgeS002G025082P03LogP2_exact : (q11EdgeS002G025082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P03LogP2 := by
  have hBridge1 : q11EdgeS002G025082P03LogP2 = N3.frac (187847332058486027288308872243990476726100625) (931588965937493532275736397289048431990624641681) := rfl
  have hBridge2 : q11EdgeS002G025082P03LogP1 = N3.frac (13705740843109723242025) (965188564964118051520041) := rfl
  have hBridge3 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hInt4 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117071520205 : Int) * (-117071520205 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 982440107571 * 982440107571 := rfl
  have hBridge8 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P03LogY ^ 2) = (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) := pow_two q11EdgeS002G025082P03LogY
  have hBridge10 : (q11EdgeS002G025082P03LogY ^ 2) = N3.frac (13705740843109723242025) (965188564964118051520041) := hBridge9.trans hBridge8
  have hInt11 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (931588965937493532275736397289048431990624641681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13705740843109723242025 : Int) * (13705740843109723242025 : Int) * (931588965937493532275736397289048431990624641681 : Int) = (187847332058486027288308872243990476726100625 : Int) * 965188564964118051520041 * 965188564964118051520041 := rfl
  have hBridge15 : (q11EdgeS002G025082P03LogP1 * (q11EdgeS002G025082P03LogY ^ 2)) = N3.frac (187847332058486027288308872243990476726100625) (931588965937493532275736397289048431990624641681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (931588965937493532275736397289048431990624641681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (931588965937493532275736397289048431990624641681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187847332058486027288308872243990476726100625 : Int) * 931588965937493532275736397289048431990624641681 = (187847332058486027288308872243990476726100625 : Int) * 931588965937493532275736397289048431990624641681 := rfl
  have hBridge19 : (q11EdgeS002G025082P03LogP1 * (q11EdgeS002G025082P03LogY ^ 2)) = q11EdgeS002G025082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P03LogY ^ 2) 1 q11EdgeS002G025082P03LogP1 q11EdgeS002G025082P03LogP2 q11EdgeS002G025082P03LogP1_exact hBridge19
theorem q11EdgeS002G025082P03LogP3_exact : (q11EdgeS002G025082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P03LogP3 := by
  have hBridge1 : q11EdgeS002G025082P03LogP3 = N3.frac (2574586851263186427229391250540965207010140432119939943511378765625) (899159017169616034833731774939838792961767949045100051514895513015428921) := rfl
  have hBridge2 : q11EdgeS002G025082P03LogP2 = N3.frac (187847332058486027288308872243990476726100625) (931588965937493532275736397289048431990624641681) := rfl
  have hBridge3 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hInt4 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117071520205 : Int) * (-117071520205 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 982440107571 * 982440107571 := rfl
  have hBridge8 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P03LogY ^ 2) = (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) := pow_two q11EdgeS002G025082P03LogY
  have hBridge10 : (q11EdgeS002G025082P03LogY ^ 2) = N3.frac (13705740843109723242025) (965188564964118051520041) := hBridge9.trans hBridge8
  have hInt11 : (931588965937493532275736397289048431990624641681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (899159017169616034833731774939838792961767949045100051514895513015428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187847332058486027288308872243990476726100625 : Int) * (13705740843109723242025 : Int) * (899159017169616034833731774939838792961767949045100051514895513015428921 : Int) = (2574586851263186427229391250540965207010140432119939943511378765625 : Int) * 931588965937493532275736397289048431990624641681 * 965188564964118051520041 := rfl
  have hBridge15 : (q11EdgeS002G025082P03LogP2 * (q11EdgeS002G025082P03LogY ^ 2)) = N3.frac (2574586851263186427229391250540965207010140432119939943511378765625) (899159017169616034833731774939838792961767949045100051514895513015428921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (899159017169616034833731774939838792961767949045100051514895513015428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (899159017169616034833731774939838792961767949045100051514895513015428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2574586851263186427229391250540965207010140432119939943511378765625 : Int) * 899159017169616034833731774939838792961767949045100051514895513015428921 = (2574586851263186427229391250540965207010140432119939943511378765625 : Int) * 899159017169616034833731774939838792961767949045100051514895513015428921 := rfl
  have hBridge19 : (q11EdgeS002G025082P03LogP2 * (q11EdgeS002G025082P03LogY ^ 2)) = q11EdgeS002G025082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P03LogY ^ 2) 2 q11EdgeS002G025082P03LogP2 q11EdgeS002G025082P03LogP3 q11EdgeS002G025082P03LogP2_exact hBridge19
theorem q11EdgeS002G025082P03LogP4_exact : (q11EdgeS002G025082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P03LogP4 := by
  have hBridge1 : q11EdgeS002G025082P03LogP4 = N3.frac (35286620161491112374196648273893738228737355373257807823753751037519850762517117625390625) (867858001456488484732788852985504071252998838936046228236247963573308685470997685727609642505761) := rfl
  have hBridge2 : q11EdgeS002G025082P03LogP3 = N3.frac (2574586851263186427229391250540965207010140432119939943511378765625) (899159017169616034833731774939838792961767949045100051514895513015428921) := rfl
  have hBridge3 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hInt4 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117071520205 : Int) * (-117071520205 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 982440107571 * 982440107571 := rfl
  have hBridge8 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P03LogY ^ 2) = (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) := pow_two q11EdgeS002G025082P03LogY
  have hBridge10 : (q11EdgeS002G025082P03LogY ^ 2) = N3.frac (13705740843109723242025) (965188564964118051520041) := hBridge9.trans hBridge8
  have hInt11 : (899159017169616034833731774939838792961767949045100051514895513015428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (867858001456488484732788852985504071252998838936046228236247963573308685470997685727609642505761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2574586851263186427229391250540965207010140432119939943511378765625 : Int) * (13705740843109723242025 : Int) * (867858001456488484732788852985504071252998838936046228236247963573308685470997685727609642505761 : Int) = (35286620161491112374196648273893738228737355373257807823753751037519850762517117625390625 : Int) * 899159017169616034833731774939838792961767949045100051514895513015428921 * 965188564964118051520041 := rfl
  have hBridge15 : (q11EdgeS002G025082P03LogP3 * (q11EdgeS002G025082P03LogY ^ 2)) = N3.frac (35286620161491112374196648273893738228737355373257807823753751037519850762517117625390625) (867858001456488484732788852985504071252998838936046228236247963573308685470997685727609642505761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867858001456488484732788852985504071252998838936046228236247963573308685470997685727609642505761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (867858001456488484732788852985504071252998838936046228236247963573308685470997685727609642505761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35286620161491112374196648273893738228737355373257807823753751037519850762517117625390625 : Int) * 867858001456488484732788852985504071252998838936046228236247963573308685470997685727609642505761 = (35286620161491112374196648273893738228737355373257807823753751037519850762517117625390625 : Int) * 867858001456488484732788852985504071252998838936046228236247963573308685470997685727609642505761 := rfl
  have hBridge19 : (q11EdgeS002G025082P03LogP3 * (q11EdgeS002G025082P03LogY ^ 2)) = q11EdgeS002G025082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P03LogY ^ 2) 3 q11EdgeS002G025082P03LogP3 q11EdgeS002G025082P03LogP4 q11EdgeS002G025082P03LogP3_exact hBridge19
theorem q11EdgeS002G025082P03LogP5_exact : (q11EdgeS002G025082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P03LogP5 := by
  have hBridge1 : q11EdgeS002G025082P03LogP5 = N3.frac (483629271162647757012753235469131309887056288987868790312445131829956115388186937965909009387213003832041015625) (837646619018415594422082978868239160172669594370790638087724997121419089629703912617052173892925454222136897690149456201) := rfl
  have hBridge2 : q11EdgeS002G025082P03LogP4 = N3.frac (35286620161491112374196648273893738228737355373257807823753751037519850762517117625390625) (867858001456488484732788852985504071252998838936046228236247963573308685470997685727609642505761) := rfl
  have hBridge3 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hInt4 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117071520205 : Int) * (-117071520205 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 982440107571 * 982440107571 := rfl
  have hBridge8 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P03LogY ^ 2) = (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) := pow_two q11EdgeS002G025082P03LogY
  have hBridge10 : (q11EdgeS002G025082P03LogY ^ 2) = N3.frac (13705740843109723242025) (965188564964118051520041) := hBridge9.trans hBridge8
  have hInt11 : (867858001456488484732788852985504071252998838936046228236247963573308685470997685727609642505761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (837646619018415594422082978868239160172669594370790638087724997121419089629703912617052173892925454222136897690149456201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35286620161491112374196648273893738228737355373257807823753751037519850762517117625390625 : Int) * (13705740843109723242025 : Int) * (837646619018415594422082978868239160172669594370790638087724997121419089629703912617052173892925454222136897690149456201 : Int) = (483629271162647757012753235469131309887056288987868790312445131829956115388186937965909009387213003832041015625 : Int) * 867858001456488484732788852985504071252998838936046228236247963573308685470997685727609642505761 * 965188564964118051520041 := rfl
  have hBridge15 : (q11EdgeS002G025082P03LogP4 * (q11EdgeS002G025082P03LogY ^ 2)) = N3.frac (483629271162647757012753235469131309887056288987868790312445131829956115388186937965909009387213003832041015625) (837646619018415594422082978868239160172669594370790638087724997121419089629703912617052173892925454222136897690149456201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (837646619018415594422082978868239160172669594370790638087724997121419089629703912617052173892925454222136897690149456201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (837646619018415594422082978868239160172669594370790638087724997121419089629703912617052173892925454222136897690149456201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (483629271162647757012753235469131309887056288987868790312445131829956115388186937965909009387213003832041015625 : Int) * 837646619018415594422082978868239160172669594370790638087724997121419089629703912617052173892925454222136897690149456201 = (483629271162647757012753235469131309887056288987868790312445131829956115388186937965909009387213003832041015625 : Int) * 837646619018415594422082978868239160172669594370790638087724997121419089629703912617052173892925454222136897690149456201 := rfl
  have hBridge19 : (q11EdgeS002G025082P03LogP4 * (q11EdgeS002G025082P03LogY ^ 2)) = q11EdgeS002G025082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P03LogY ^ 2) 4 q11EdgeS002G025082P03LogP4 q11EdgeS002G025082P03LogP5 q11EdgeS002G025082P03LogP4_exact hBridge19
theorem q11EdgeS002G025082P03LogP6_exact : (q11EdgeS002G025082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P03LogP6 := by
  have hBridge1 : q11EdgeS002G025082P03LogP6 = N3.frac (6628497454697288830882185244232202973916098406152287163521696244086745254142805821392333313800372763997641229262453960682148681640625) (808486938157429863325841641665859077301200337158374893407617505846890750232342989440038422362338512599956850469357463571371675386900997603224241) := rfl
  have hBridge2 : q11EdgeS002G025082P03LogP5 = N3.frac (483629271162647757012753235469131309887056288987868790312445131829956115388186937965909009387213003832041015625) (837646619018415594422082978868239160172669594370790638087724997121419089629703912617052173892925454222136897690149456201) := rfl
  have hBridge3 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hInt4 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117071520205 : Int) * (-117071520205 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 982440107571 * 982440107571 := rfl
  have hBridge8 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P03LogY ^ 2) = (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) := pow_two q11EdgeS002G025082P03LogY
  have hBridge10 : (q11EdgeS002G025082P03LogY ^ 2) = N3.frac (13705740843109723242025) (965188564964118051520041) := hBridge9.trans hBridge8
  have hInt11 : (837646619018415594422082978868239160172669594370790638087724997121419089629703912617052173892925454222136897690149456201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (808486938157429863325841641665859077301200337158374893407617505846890750232342989440038422362338512599956850469357463571371675386900997603224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (483629271162647757012753235469131309887056288987868790312445131829956115388186937965909009387213003832041015625 : Int) * (13705740843109723242025 : Int) * (808486938157429863325841641665859077301200337158374893407617505846890750232342989440038422362338512599956850469357463571371675386900997603224241 : Int) = (6628497454697288830882185244232202973916098406152287163521696244086745254142805821392333313800372763997641229262453960682148681640625 : Int) * 837646619018415594422082978868239160172669594370790638087724997121419089629703912617052173892925454222136897690149456201 * 965188564964118051520041 := rfl
  have hBridge15 : (q11EdgeS002G025082P03LogP5 * (q11EdgeS002G025082P03LogY ^ 2)) = N3.frac (6628497454697288830882185244232202973916098406152287163521696244086745254142805821392333313800372763997641229262453960682148681640625) (808486938157429863325841641665859077301200337158374893407617505846890750232342989440038422362338512599956850469357463571371675386900997603224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (808486938157429863325841641665859077301200337158374893407617505846890750232342989440038422362338512599956850469357463571371675386900997603224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (808486938157429863325841641665859077301200337158374893407617505846890750232342989440038422362338512599956850469357463571371675386900997603224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6628497454697288830882185244232202973916098406152287163521696244086745254142805821392333313800372763997641229262453960682148681640625 : Int) * 808486938157429863325841641665859077301200337158374893407617505846890750232342989440038422362338512599956850469357463571371675386900997603224241 = (6628497454697288830882185244232202973916098406152287163521696244086745254142805821392333313800372763997641229262453960682148681640625 : Int) * 808486938157429863325841641665859077301200337158374893407617505846890750232342989440038422362338512599956850469357463571371675386900997603224241 := rfl
  have hBridge19 : (q11EdgeS002G025082P03LogP5 * (q11EdgeS002G025082P03LogY ^ 2)) = q11EdgeS002G025082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P03LogY ^ 2) 5 q11EdgeS002G025082P03LogP5 q11EdgeS002G025082P03LogP6 q11EdgeS002G025082P03LogP5_exact hBridge19
def q11EdgeS002G025082P03LogPositive : QI := ⟨((315237818913 : Rat) / 274877906944), ((1260951275659 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G025082P03LogPositive_exact : logPos q11EdgeS002G025082P03LogArgument q11EdgeS002G025082P03LogK = q11EdgeS002G025082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082P03LogArgument q11EdgeS002G025082P03LogK q11EdgeS002G025082P03LogDown q11EdgeS002G025082P03LogUp q11EdgeS002G025082P03LogY q11EdgeS002G025082P03LogH0 q11EdgeS002G025082P03LogP6 q11EdgeS002G025082P03LogPositive
    q11EdgeS002G025082P03LogDown_exact q11EdgeS002G025082P03LogUp_exact q11EdgeS002G025082P03LogY_exact q11EdgeS002G025082P03LogH0_exact q11EdgeS002G025082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P03LogDown = N3.frac (432684293683) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G025082P03LogUp = N3.frac (865368587367) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082P03LogY = N3.frac (-117071520205) (982440107571) := rfl
  have hBridge7 : q11EdgeS002G025082P03LogH0 = N3.frac (21602237717573104120364352871755512173641211993255020938179494243678310225451913694359298229059664063212424455867919926484) (21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159) := rfl
  have hBridge8 : q11EdgeS002G025082P03LogP6 = N3.frac (6628497454697288830882185244232202973916098406152287163521696244086745254142805821392333313800372763997641229262453960682148681640625) (808486938157429863325841641665859077301200337158374893407617505846890750232342989440038422362338512599956850469357463571371675386900997603224241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (432684293683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432684293682 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (982440107571 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 982440107570 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-117071520205 : Int) * 1 < (0 : Int) * 982440107571 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117071520204 rfl
  have hBridge16 : q11EdgeS002G025082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G025082P03LogY) = N3.frac (117071520205) (982440107571) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-117071520205) (982440107571))
  have hInt18 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21122065952036707889359721139654825675788400190848932590609423081603570984608799530021658927439317081101592054002432098214224886942789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-117071520205 : Int) * (21602237717573104120364352871755512173641211993255020938179494243678310225451913694359298229059664063212424455867919926484 : Int) * (21122065952036707889359721139654825675788400190848932590609423081603570984608799530021658927439317081101592054002432098214224886942789 : Int) = (-2529006809426072742591804089187475217256560618289043507481778716265466489079251819325100777152979179526885746892177318484693720609220 : Int) * 982440107571 * 21499596554806000256833463124284805111098519588850293044251608259449756633829067090504339129918419991701513707380502709159 := rfl
  have hBridge22 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogH0) = N3.frac (-2529006809426072742591804089187475217256560618289043507481778716265466489079251819325100777152979179526885746892177318484693720609220) (21122065952036707889359721139654825675788400190848932590609423081603570984608799530021658927439317081101592054002432098214224886942789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21122065952036707889359721139654825675788400190848932590609423081603570984608799530021658927439317081101592054002432098214224886942789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21122065952036707889359721139654825675788400190848932590609423081603570984608799530021658927439317081101592054002432098214224886942789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2529006809426072742591804089187475217256560618289043507481778716265466489079251819325100777152979179526885746892177318484693720609220 : Int) * (21122065952036707889359721139654825675788400190848932590609423081603570984608799530021658927439317081101592054002432098214224886942789 : Int) = (-5058013618852145485183608178374950434513121236578087014963557432530932978158503638650201554305958359053771493784354636969387441218440 : Int) * 1 * 21122065952036707889359721139654825675788400190848932590609423081603570984608799530021658927439317081101592054002432098214224886942789 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogH0)) = N3.frac (-5058013618852145485183608178374950434513121236578087014963557432530932978158503638650201554305958359053771493784354636969387441218440) (21122065952036707889359721139654825675788400190848932590609423081603570984608799530021658927439317081101592054002432098214224886942789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (808486938157429863325841641665859077301200337158374893407617505846890750232342989440038422362338512599956850469357463571371675386900997603224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (794289994493133819458727690262317827541918063605295298742925401195042070114147939788839064720028980257817747065073908350310102603129509129638836504474828611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117071520205 : Int) * (6628497454697288830882185244232202973916098406152287163521696244086745254142805821392333313800372763997641229262453960682148681640625 : Int) * (794289994493133819458727690262317827541918063605295298742925401195042070114147939788839064720028980257817747065073908350310102603129509129638836504474828611 : Int) = (776008273696384721523344577794683210172479602530625782971192400795474008793067351674524170778674945376881551743940416105882444965504542236328125 : Int) * 982440107571 * 808486938157429863325841641665859077301200337158374893407617505846890750232342989440038422362338512599956850469357463571371675386900997603224241 := rfl
  have hBridge32 : ((-q11EdgeS002G025082P03LogY) * q11EdgeS002G025082P03LogP6) = N3.frac (776008273696384721523344577794683210172479602530625782971192400795474008793067351674524170778674945376881551743940416105882444965504542236328125) (794289994493133819458727690262317827541918063605295298742925401195042070114147939788839064720028980257817747065073908350310102603129509129638836504474828611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (982440107571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-117071520205 : Int) * (-117071520205 : Int) * (965188564964118051520041 : Int) = (13705740843109723242025 : Int) * 982440107571 * 982440107571 := rfl
  have hBridge37 : (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) = N3.frac (13705740843109723242025) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G025082P03LogY ^ 2) = (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogY) := pow_two q11EdgeS002G025082P03LogY
  have hBridge39 : (q11EdgeS002G025082P03LogY ^ 2) = N3.frac (13705740843109723242025) (965188564964118051520041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 965188564964118051520041 - (13705740843109723242025 : Int) * 1) * (965188564964118051520041 : Int) = (951482824121008328278016 : Int) * 1 * 965188564964118051520041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G025082P03LogY ^ 2)) = N3.frac (951482824121008328278016) (965188564964118051520041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (794289994493133819458727690262317827541918063605295298742925401195042070114147939788839064720028980257817747065073908350310102603129509129638836504474828611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (965188564964118051520041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (783011024544704464864871280227865122550037894463064223740319007358247784422611668696368978188969322039955316165783421787905569546365489834734982131756302336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (951482824121008328278016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (776008273696384721523344577794683210172479602530625782971192400795474008793067351674524170778674945376881551743940416105882444965504542236328125 : Int) * 965188564964118051520041 * (783011024544704464864871280227865122550037894463064223740319007358247784422611668696368978188969322039955316165783421787905569546365489834734982131756302336 : Int) = (776008273696384721523344577794683210172479602530625782971192400795474008793067351674524170778674945376881551743940416105882444965504542236328125 : Int) * 794289994493133819458727690262317827541918063605295298742925401195042070114147939788839064720028980257817747065073908350310102603129509129638836504474828611 * (951482824121008328278016 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G025082P03LogY) * q11EdgeS002G025082P03LogP6) / ((1 : Rat) - (q11EdgeS002G025082P03LogY ^ 2))) = N3.frac (776008273696384721523344577794683210172479602530625782971192400795474008793067351674524170778674945376881551743940416105882444965504542236328125) (783011024544704464864871280227865122550037894463064223740319007358247784422611668696368978188969322039955316165783421787905569546365489834734982131756302336) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (783011024544704464864871280227865122550037894463064223740319007358247784422611668696368978188969322039955316165783421787905569546365489834734982131756302336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (391505512272352232432435640113932561275018947231532111870159503679123892211305834348184489094484661019977658082891710893952784773182744917367491065878151168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (776008273696384721523344577794683210172479602530625782971192400795474008793067351674524170778674945376881551743940416105882444965504542236328125 : Int) * (391505512272352232432435640113932561275018947231532111870159503679123892211305834348184489094484661019977658082891710893952784773182744917367491065878151168 : Int) = (776008273696384721523344577794683210172479602530625782971192400795474008793067351674524170778674945376881551743940416105882444965504542236328125 : Int) * 1 * 783011024544704464864871280227865122550037894463064223740319007358247784422611668696368978188969322039955316165783421787905569546365489834734982131756302336 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G025082P03LogY) * q11EdgeS002G025082P03LogP6) / ((1 : Rat) - (q11EdgeS002G025082P03LogY ^ 2)))) = N3.frac (776008273696384721523344577794683210172479602530625782971192400795474008793067351674524170778674945376881551743940416105882444965504542236328125) (391505512272352232432435640113932561275018947231532111870159503679123892211305834348184489094484661019977658082891710893952784773182744917367491065878151168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G025082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G025082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G025082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G025082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((865368587367 : Int) * 549755813888 - (432684293683 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G025082P03LogUp - q11EdgeS002G025082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (865368587366 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (432684293683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (865368587366 : Int) = (1 : Int) * 1099511627776 * (432684293683 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G025082P03LogUp - q11EdgeS002G025082P03LogDown) / q11EdgeS002G025082P03LogDown) = N3.frac (1) (865368587366) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (21122065952036707889359721139654825675788400190848932590609423081603570984608799530021658927439317081101592054002432098214224886942789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (391505512272352232432435640113932561275018947231532111870159503679123892211305834348184489094484661019977658082891710893952784773182744917367491065878151168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5058013618852145485183608178374950434513121236578087014963557432530932978158503638650201554305958359053771493784354636969387441218440 : Int) * 391505512272352232432435640113932561275018947231532111870159503679123892211305834348184489094484661019977658082891710893952784773182744917367491065878151168 - (776008273696384721523344577794683210172479602530625782971192400795474008793067351674524170778674945376881551743940416105882444965504542236328125 : Int) * 21122065952036707889359721139654825675788400190848932590609423081603570984608799530021658927439317081101592054002432098214224886942789) * (30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936 : Int) = (-7218919623821693832763750303612260804747674876757411196019552007016480939072700627947131531395309712227100159111942979547375482413131436670768238791355988185 : Int) * 21122065952036707889359721139654825675788400190848932590609423081603570984608799530021658927439317081101592054002432098214224886942789 * 391505512272352232432435640113932561275018947231532111870159503679123892211305834348184489094484661019977658082891710893952784773182744917367491065878151168 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P03LogY) * q11EdgeS002G025082P03LogP6) / ((1 : Rat) - (q11EdgeS002G025082P03LogY ^ 2))))) = N3.frac (-7218919623821693832763750303612260804747674876757411196019552007016480939072700627947131531395309712227100159111942979547375482413131436670768238791355988185) (30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G025082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14374696943746148060463688034426120385254125088132845217705860988279600000510477659611800031793269585866107784453707570473844732062850646322868734394368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7218919623821693832763750303612260804747674876757411196019552007016480939072700627947131531395309712227100159111942979547375482413131436670768238791355988185 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936) * (14374696943746148060463688034426120385254125088132845217705860988279600000510477659611800031793269585866107784453707570473844732062850646322868734394368000000000000000000000 : Int) = (16485312197202701949278856404584640612106295159403715219870250806803383368143071952451235826911932708636505912263640418590964666184748439113130965468199364814627996394248787 : Int) * 30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P03LogY) * q11EdgeS002G025082P03LogP6) / ((1 : Rat) - (q11EdgeS002G025082P03LogY ^ 2))))) + ((q11EdgeS002G025082P03LogK : Rat) * L2.lo)) = N3.frac (16485312197202701949278856404584640612106295159403715219870250806803383368143071952451235826911932708636505912263640418590964666184748439113130965468199364814627996394248787) (14374696943746148060463688034426120385254125088132845217705860988279600000510477659611800031793269585866107784453707570473844732062850646322868734394368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (21122065952036707889359721139654825675788400190848932590609423081603570984608799530021658927439317081101592054002432098214224886942789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (391505512272352232432435640113932561275018947231532111870159503679123892211305834348184489094484661019977658082891710893952784773182744917367491065878151168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5058013618852145485183608178374950434513121236578087014963557432530932978158503638650201554305958359053771493784354636969387441218440 : Int) * 391505512272352232432435640113932561275018947231532111870159503679123892211305834348184489094484661019977658082891710893952784773182744917367491065878151168 + (776008273696384721523344577794683210172479602530625782971192400795474008793067351674524170778674945376881551743940416105882444965504542236328125 : Int) * 21122065952036707889359721139654825675788400190848932590609423081603570984608799530021658927439317081101592054002432098214224886942789) * (30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936 : Int) = (-7218919623702188558614507056497665739767293662390849337229835636438917309350197630592999159237432989927184217523903220578808658332825540146080539286961456935 : Int) * 21122065952036707889359721139654825675788400190848932590609423081603570984608799530021658927439317081101592054002432098214224886942789 * 391505512272352232432435640113932561275018947231532111870159503679123892211305834348184489094484661019977658082891710893952784773182744917367491065878151168 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P03LogY) * q11EdgeS002G025082P03LogP6) / ((1 : Rat) - (q11EdgeS002G025082P03LogY ^ 2))))) = N3.frac (-7218919623702188558614507056497665739767293662390849337229835636438917309350197630592999159237432989927184217523903220578808658332825540146080539286961456935) (30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (865368587366 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7218919623702188558614507056497665739767293662390849337229835636438917309350197630592999159237432989927184217523903220578808658332825540146080539286961456935 : Int) * 865368587366 + (1 : Int) * 30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936) * (30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936 : Int) = (-7218919623667352622939133194746764547316286689588509902540866808040897714273750317972566782916691922945417188830947501849026676214569889883779646034598496039 : Int) * 30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936 * 865368587366 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P03LogY) * q11EdgeS002G025082P03LogP6) / ((1 : Rat) - (q11EdgeS002G025082P03LogY ^ 2))))) + ((q11EdgeS002G025082P03LogUp - q11EdgeS002G025082P03LogDown) / q11EdgeS002G025082P03LogDown)) = N3.frac (-7218919623667352622939133194746764547316286689588509902540866808040897714273750317972566782916691922945417188830947501849026676214569889883779646034598496039) (30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G025082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14374696943746148060463688034426120385254125088132845217705860988279600000510477659611800031793269585866107784453707570473844732062850646322868734394368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7218919623667352622939133194746764547316286689588509902540866808040897714273750317972566782916691922945417188830947501849026676214569889883779646034598496039 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936) * (14374696943746148060463688034426120385254125088132845217705860988279600000510477659611800031793269585866107784453707570473844732062850646322868734394368000000000000000000000 : Int) = (16485312197276297573194008457347358098118745985927709144924342316073688605926005604156572315578066058899769319780857156097557114201547827171153141071983751861096060523193773 : Int) * 30145924444971121897297544288772807218176458936827972614002281783292539700270549244810205660275318898538279672382661738834364427535071358637296812072617639936 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P03LogY) * q11EdgeS002G025082P03LogP6) / ((1 : Rat) - (q11EdgeS002G025082P03LogY ^ 2))))) + ((q11EdgeS002G025082P03LogUp - q11EdgeS002G025082P03LogDown) / q11EdgeS002G025082P03LogDown)) + ((q11EdgeS002G025082P03LogK : Rat) * L2.hi)) = N3.frac (16485312197276297573194008457347358098118745985927709144924342316073688605926005604156572315578066058899769319780857156097557114201547827171153141071983751861096060523193773) (14374696943746148060463688034426120385254125088132845217705860988279600000510477659611800031793269585866107784453707570473844732062850646322868734394368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14374696943746148060463688034426120385254125088132845217705860988279600000510477659611800031793269585866107784453707570473844732062850646322868734394368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1260951275652 : Int) * 14374696943746148060463688034426120385254125088132845217705860988279600000510477659611800031793269585866107784453707570473844732062850646322868734394368000000000000000000000 ≤ (16485312197202701949278856404584640612106295159403715219870250806803383368143071952451235826911932708636505912263640418590964666184748439113130965468199364814627996394248787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14278853574010541110436037049438882576400210835012134017622300799167848817402088109131078425298989011013102574533367447261551913979839963085232326692952811341942439083507712 rfl
  have hInt115 : (16485312197202701949278856404584640612106295159403715219870250806803383368143071952451235826911932708636505912263640418590964666184748439113130965468199364814627996394248787 : Int) * 1099511627776 < ((1260951275652 : Int)+1) * 14374696943746148060463688034426120385254125088132845217705860988279600000510477659611800031793269585866107784453707570473844732062850646322868734394368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95843369735606950027650984987237808853914253120711200083560189111751183108389550480721606494280574853005209920340123212292818083010683237636407701415188658057560916492287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P03LogY) * q11EdgeS002G025082P03LogP6) / ((1 : Rat) - (q11EdgeS002G025082P03LogY ^ 2))))) + ((q11EdgeS002G025082P03LogK : Rat) * L2.lo))) = N3.frac (1260951275652) 1099511627776 := root129_rdn_cert (1260951275652 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14374696943746148060463688034426120385254125088132845217705860988279600000510477659611800031793269585866107784453707570473844732062850646322868734394368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1260951275659 : Int)-1) * 14374696943746148060463688034426120385254125088132845217705860988279600000510477659611800031793269585866107784453707570473844732062850646322868734394368000000000000000000000 < (16485312197276297573194008457347358098118745985927709144924342316073688605926005604156572315578066058899769319780857156097557114201547827171153141071983751861096060523193773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8949916159672800391337249773650479939428616763174566918041040844582365553481583110568733186380478828927865668676696074398241678919393918369906947523254953357799553497038847 rfl
  have hInt119 : (16485312197276297573194008457347358098118745985927709144924342316073688605926005604156572315578066058899769319780857156097557114201547827171153141071983751861096060523193773 : Int) * 1099511627776 ≤ (1260951275659 : Int) * 14374696943746148060463688034426120385254125088132845217705860988279600000510477659611800031793269585866107784453707570473844732062850646322868734394368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5424780784073347669126438260775640445825508324958278299664820143697234447028894549043066845412790756938242115777011496075603053143456727952961786871113046642200446502961152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P03LogY) * q11EdgeS002G025082P03LogP6) / ((1 : Rat) - (q11EdgeS002G025082P03LogY ^ 2))))) + ((q11EdgeS002G025082P03LogUp - q11EdgeS002G025082P03LogDown) / q11EdgeS002G025082P03LogDown)) + ((q11EdgeS002G025082P03LogK : Rat) * L2.hi))) = N3.frac (1260951275659) 1099511627776 := root129_rup_cert (1260951275659 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G025082P03LogPositive.lo = N3.frac (315237818913) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G025082P03LogPositive.hi = N3.frac (1260951275659) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1260951275652 : Int) * 274877906944 = (315237818913 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P03LogY) * q11EdgeS002G025082P03LogP6) / ((1 : Rat) - (q11EdgeS002G025082P03LogY ^ 2))))) + ((q11EdgeS002G025082P03LogK : Rat) * L2.lo))) = q11EdgeS002G025082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1260951275659 : Int) * 1099511627776 = (1260951275659 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G025082P03LogY * q11EdgeS002G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P03LogY) * q11EdgeS002G025082P03LogP6) / ((1 : Rat) - (q11EdgeS002G025082P03LogY ^ 2))))) + ((q11EdgeS002G025082P03LogUp - q11EdgeS002G025082P03LogDown) / q11EdgeS002G025082P03LogDown)) + ((q11EdgeS002G025082P03LogK : Rat) * L2.hi))) = q11EdgeS002G025082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G025082P03LogValue : QI := ⟨((315237818913 : Rat) / 274877906944), ((1260951275659 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G025082P03LogValue_exact : logI q11EdgeS002G025082P03LogArgument = q11EdgeS002G025082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082P03LogArgument q11EdgeS002G025082P03LogK q11EdgeS002G025082P03LogPositive q11EdgeS002G025082P03LogValue q11EdgeS002G025082P03LogK_exact q11EdgeS002G025082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P03LogArgument = N3.frac (4983962223892418398077107931462510669548961) (1583118597545571073007264115373453126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1583118597545571073007264115373453126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1583118597545571073007264115373453126562499 rfl
  have hInt7 : (0 : Int) * 1583118597545571073007264115373453126562500 < (4983962223892418398077107931462510669548961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4983962223892418398077107931462510669548960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P03LogPositive.lo = N3.frac (315237818913) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G025082P03LogPositive.hi = N3.frac (1260951275659) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G025082P03LogValue.lo = N3.frac (315237818913) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G025082P03LogValue.hi = N3.frac (1260951275659) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315237818913 : Int) * 274877906944 = (315237818913 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G025082P03LogPositive.lo = q11EdgeS002G025082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1260951275659 : Int) * 1099511627776 = (1260951275659 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G025082P03LogPositive.hi = q11EdgeS002G025082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082P03AtanMagnitude : Rat := ((740125846322466521573 : Rat) / 77377723137500000000)
def q11EdgeS002G025082P03AtanReduced : Rat := ((77377723137500000000 : Rat) / 740125846322466521573)
def q11EdgeS002G025082P03AtanRatio : Rat := ((77377723137500000000 : Rat) / 740125846322466521573)
def q11EdgeS002G025082P03AtanDown : Rat := ((114950324655 : Rat) / 1099511627776)
def q11EdgeS002G025082P03AtanUp : Rat := ((7184395291 : Rat) / 68719476736)
def q11EdgeS002G025082P03AtanIndex : Nat := 0
theorem q11EdgeS002G025082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082P03AtanArgument = q11EdgeS002G025082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082P03AtanArgument = N3.frac (740125846322466521573) (77377723137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (77377723137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77377723137499999999 rfl
  have hInt5 : (0 : Int) * 77377723137500000000 ≤ (740125846322466521573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740125846322466521573 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082P03AtanMagnitude = N3.frac (740125846322466521573) (77377723137500000000) := rfl
  have hInt8 : (77377723137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77377723137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (740125846322466521573 : Int) * 77377723137500000000 = (740125846322466521573 : Int) * 77377723137500000000 := rfl
  have hBridge11 : q11EdgeS002G025082P03AtanArgument = q11EdgeS002G025082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082P03AtanMagnitude = q11EdgeS002G025082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G025082P03AtanMagnitude = N3.frac (740125846322466521573) (77377723137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (77377723137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77377723137499999999 rfl
  have hInt5 : (1 : Int) * 77377723137500000000 < (740125846322466521573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662748123184966521572 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (77377723137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (740125846322466521573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (740125846322466521573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 77377723137500000000 * (740125846322466521573 : Int) = (77377723137500000000 : Int) * 1 * (740125846322466521573 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082P03AtanMagnitude) = N3.frac (77377723137500000000) (740125846322466521573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082P03AtanReduced = N3.frac (77377723137500000000) (740125846322466521573) := rfl
  have hInt14 : (740125846322466521573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (740125846322466521573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (77377723137500000000 : Int) * 740125846322466521573 = (77377723137500000000 : Int) * 740125846322466521573 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082P03AtanMagnitude) = q11EdgeS002G025082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082P03AtanIndex_exact : atIdx q11EdgeS002G025082P03AtanReduced = q11EdgeS002G025082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G025082P03AtanReduced = N3.frac (77377723137500000000) (740125846322466521573) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (740125846322466521573 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740125846322466521572 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (77377723137500000000 : Int) * 8 < (1 : Int) * 740125846322466521573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121104061222466521572 rfl
  have hBridge13 : q11EdgeS002G025082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G025082P03AtanIndex]
theorem q11EdgeS002G025082P03AtanRatio_exact : (q11EdgeS002G025082P03AtanReduced - (q11EdgeS002G025082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082P03AtanReduced * ((q11EdgeS002G025082P03AtanIndex : Rat) / 4)) = q11EdgeS002G025082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G025082P03AtanReduced = N3.frac (77377723137500000000) (740125846322466521573) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G025082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G025082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G025082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (740125846322466521573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (740125846322466521573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((77377723137500000000 : Int) * 1 - (0 : Int) * 740125846322466521573) * (740125846322466521573 : Int) = (77377723137500000000 : Int) * 740125846322466521573 * 1 := rfl
  have hBridge16 : (q11EdgeS002G025082P03AtanReduced - ((q11EdgeS002G025082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (77377723137500000000) (740125846322466521573) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (740125846322466521573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77377723137500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 740125846322466521573 * 1 := rfl
  have hBridge22 : (q11EdgeS002G025082P03AtanReduced * ((q11EdgeS002G025082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082P03AtanReduced * ((q11EdgeS002G025082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (740125846322466521573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (740125846322466521573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (77377723137500000000 : Int) * 1 * (740125846322466521573 : Int) = (77377723137500000000 : Int) * 740125846322466521573 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P03AtanReduced - ((q11EdgeS002G025082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P03AtanReduced * ((q11EdgeS002G025082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (77377723137500000000) (740125846322466521573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082P03AtanRatio = N3.frac (77377723137500000000) (740125846322466521573) := rfl
  have hInt35 : (740125846322466521573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (740125846322466521573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (77377723137500000000 : Int) * 740125846322466521573 = (77377723137500000000 : Int) * 740125846322466521573 := rfl
  have hBridge38 : ((q11EdgeS002G025082P03AtanReduced - ((q11EdgeS002G025082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P03AtanReduced * ((q11EdgeS002G025082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082P03AtanDown_exact : rdn q11EdgeS002G025082P03AtanRatio = q11EdgeS002G025082P03AtanDown := by
  have hBridge1 : q11EdgeS002G025082P03AtanRatio = N3.frac (77377723137500000000) (740125846322466521573) := rfl
  have hInt2 : 0 < (740125846322466521573 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114950324655 : Int) * 740125846322466521573 ≤ (77377723137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189118392015088717685 rfl
  have hInt4 : (77377723137500000000 : Int) * 1099511627776 < ((114950324655 : Int)+1) * 740125846322466521573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551007454307377803887 rfl
  have hBridge5 : (rdn q11EdgeS002G025082P03AtanRatio) = N3.frac (114950324655) 1099511627776 := root129_rdn_cert (114950324655 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114950324655 : Int) * 1099511627776 = (114950324655 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082P03AtanRatio) = q11EdgeS002G025082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082P03AtanUp_exact : rup q11EdgeS002G025082P03AtanRatio = q11EdgeS002G025082P03AtanUp := by
  have hBridge1 : q11EdgeS002G025082P03AtanRatio = N3.frac (77377723137500000000) (740125846322466521573) := rfl
  have hInt2 : 0 < (740125846322466521573 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114950324656 : Int)-1) * 740125846322466521573 < (77377723137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189118392015088717684 rfl
  have hInt4 : (77377723137500000000 : Int) * 1099511627776 ≤ (114950324656 : Int) * 740125846322466521573 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551007454307377803888 rfl
  have hBridge5 : (rup q11EdgeS002G025082P03AtanRatio) = N3.frac (114950324656) 1099511627776 := root129_rup_cert (114950324656 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P03AtanUp = N3.frac (7184395291) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114950324656 : Int) * 68719476736 = (7184395291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082P03AtanRatio) = q11EdgeS002G025082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082P03AtanH0 : Rat := ((198113537810738412077160275094416995061541975679119139505896402392930740818325204792270839392437939676143943326596475613977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G025082P03AtanH1 : Rat := ((163400749340165388286656196462522940347042954913017056659106222723082246236741561868874906304565397 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G025082P03AtanH2 : Rat := ((134994031081780675542380554285559210673764288396709076049069273130671938877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G025082P03AtanH3 : Rat := ((15941071749647679436225191151789581660055526451911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G025082P03AtanH4 : Rat := ((13179261821516311813946711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G025082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P03AtanP1 : Rat := ((13213577138289900869025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G025082P03AtanP2 : Rat := ((174598620789537526034554187214761450204450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G025082P03AtanP3 : Rat := ((2307072344041580855500718366628409615597266093072150750110204390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G025082P03AtanP4 : Rat := ((30484678381608725591063971822602316643952757969536064970941530750952475398612558062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G025082P03AtanP5 : Rat := ((402811649331345430886174435296986365078111573390369174612929644776664411788779217604041842556241512791025390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G025082P03AtanP6 : Rat := ((5322582800641514419532864199106684318544191651563911732177115242709254259532370319680651977123819641131544315135918445213027587890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G025082P03AtanH6_exact : hsum (-q11EdgeS002G025082P03AtanDown ^ 2) 6 0 = q11EdgeS002G025082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114950324655 : Int) * (114950324655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13213577138289900869025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03AtanDown ^ 2) = (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) := pow_two q11EdgeS002G025082P03AtanDown
  have hBridge8 : (q11EdgeS002G025082P03AtanDown ^ 2) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P03AtanDown ^ 2)) = N3.frac (-13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082P03AtanH5_exact : hsum (-q11EdgeS002G025082P03AtanDown ^ 2) 5 1 = q11EdgeS002G025082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114950324655 : Int) * (114950324655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13213577138289900869025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03AtanDown ^ 2) = (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) := pow_two q11EdgeS002G025082P03AtanDown
  have hBridge8 : (q11EdgeS002G025082P03AtanDown ^ 2) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P03AtanDown ^ 2)) = N3.frac (-13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13213577138289900869025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH6)) = q11EdgeS002G025082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P03AtanDown ^ 2) 5 0 q11EdgeS002G025082P03AtanH6 q11EdgeS002G025082P03AtanH5 q11EdgeS002G025082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_86f1e6192cbb2a52 : q11EdgeS002G025082P03AtanH4 = N3.frac (13179261821516311813946711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P03AtanH4_exact : hsum (-q11EdgeS002G025082P03AtanDown ^ 2) 4 2 = q11EdgeS002G025082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114950324655 : Int) * (114950324655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13213577138289900869025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03AtanDown ^ 2) = (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) := pow_two q11EdgeS002G025082P03AtanDown
  have hBridge8 : (q11EdgeS002G025082P03AtanDown ^ 2) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P03AtanDown ^ 2)) = N3.frac (-13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P03AtanH4 = N3.frac (13179261821516311813946711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_86f1e6192cbb2a52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13213577138289900869025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13213577138289900869025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH5) = N3.frac (-13213577138289900869025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13213577138289900869025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13179261821516311813946711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH5)) = N3.frac (13179261821516311813946711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13179261821516311813946711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13179261821516311813946711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH5)) = q11EdgeS002G025082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P03AtanDown ^ 2) 4 1 q11EdgeS002G025082P03AtanH5 q11EdgeS002G025082P03AtanH4 q11EdgeS002G025082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_738ffeda74a18670 : q11EdgeS002G025082P03AtanH3 = N3.frac (15941071749647679436225191151789581660055526451911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P03AtanH3_exact : hsum (-q11EdgeS002G025082P03AtanDown ^ 2) 3 3 = q11EdgeS002G025082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114950324655 : Int) * (114950324655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13213577138289900869025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03AtanDown ^ 2) = (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) := pow_two q11EdgeS002G025082P03AtanDown
  have hBridge8 : (q11EdgeS002G025082P03AtanDown ^ 2) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P03AtanDown ^ 2)) = N3.frac (-13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P03AtanH3 = N3.frac (15941071749647679436225191151789581660055526451911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_738ffeda74a18670
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P03AtanH4 = N3.frac (13179261821516311813946711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_86f1e6192cbb2a52
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13213577138289900869025 : Int) * (13179261821516311813946711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-19349465856036094859334572584218793737104502975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH4) = N3.frac (-19349465856036094859334572584218793737104502975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-19349465856036094859334572584218793737104502975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15941071749647679436225191151789581660055526451911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH4)) = N3.frac (15941071749647679436225191151789581660055526451911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15941071749647679436225191151789581660055526451911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15941071749647679436225191151789581660055526451911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH4)) = q11EdgeS002G025082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P03AtanDown ^ 2) 3 2 q11EdgeS002G025082P03AtanH4 q11EdgeS002G025082P03AtanH3 q11EdgeS002G025082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_44ac5ce978985160 : q11EdgeS002G025082P03AtanH2 = N3.frac (134994031081780675542380554285559210673764288396709076049069273130671938877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P03AtanH2_exact : hsum (-q11EdgeS002G025082P03AtanDown ^ 2) 2 4 = q11EdgeS002G025082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114950324655 : Int) * (114950324655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13213577138289900869025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03AtanDown ^ 2) = (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) := pow_two q11EdgeS002G025082P03AtanDown
  have hBridge8 : (q11EdgeS002G025082P03AtanDown ^ 2) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P03AtanDown ^ 2)) = N3.frac (-13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P03AtanH2 = N3.frac (134994031081780675542380554285559210673764288396709076049069273130671938877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44ac5ce978985160
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P03AtanH3 = N3.frac (15941071749647679436225191151789581660055526451911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_738ffeda74a18670
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13213577138289900869025 : Int) * (15941071749647679436225191151789581660055526451911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-210638581230983567106670654329103008990394332542716745258880873771956775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH3) = N3.frac (-210638581230983567106670654329103008990394332542716745258880873771956775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-210638581230983567106670654329103008990394332542716745258880873771956775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134994031081780675542380554285559210673764288396709076049069273130671938877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH3)) = N3.frac (134994031081780675542380554285559210673764288396709076049069273130671938877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134994031081780675542380554285559210673764288396709076049069273130671938877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134994031081780675542380554285559210673764288396709076049069273130671938877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH3)) = q11EdgeS002G025082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P03AtanDown ^ 2) 2 3 q11EdgeS002G025082P03AtanH3 q11EdgeS002G025082P03AtanH2 q11EdgeS002G025082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_59c407f3fd689b7a : q11EdgeS002G025082P03AtanH1 = N3.frac (163400749340165388286656196462522940347042954913017056659106222723082246236741561868874906304565397) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P03AtanH1_exact : hsum (-q11EdgeS002G025082P03AtanDown ^ 2) 1 5 = q11EdgeS002G025082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114950324655 : Int) * (114950324655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13213577138289900869025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03AtanDown ^ 2) = (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) := pow_two q11EdgeS002G025082P03AtanDown
  have hBridge8 : (q11EdgeS002G025082P03AtanDown ^ 2) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P03AtanDown ^ 2)) = N3.frac (-13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P03AtanH1 = N3.frac (163400749340165388286656196462522940347042954913017056659106222723082246236741561868874906304565397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59c407f3fd689b7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P03AtanH2 = N3.frac (134994031081780675542380554285559210673764288396709076049069273130671938877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44ac5ce978985160
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13213577138289900869025 : Int) * (134994031081780675542380554285559210673764288396709076049069273130671938877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-356750808581562685920158304177524159121764436148402208938660359742890882789253494297724796516985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH2) = N3.frac (-356750808581562685920158304177524159121764436148402208938660359742890882789253494297724796516985) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-356750808581562685920158304177524159121764436148402208938660359742890882789253494297724796516985 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163400749340165388286656196462522940347042954913017056659106222723082246236741561868874906304565397 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH2)) = N3.frac (163400749340165388286656196462522940347042954913017056659106222723082246236741561868874906304565397) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163400749340165388286656196462522940347042954913017056659106222723082246236741561868874906304565397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163400749340165388286656196462522940347042954913017056659106222723082246236741561868874906304565397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH2)) = q11EdgeS002G025082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P03AtanDown ^ 2) 1 4 q11EdgeS002G025082P03AtanH2 q11EdgeS002G025082P03AtanH1 q11EdgeS002G025082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ff6ff1d8716956bb : q11EdgeS002G025082P03AtanH0 = N3.frac (198113537810738412077160275094416995061541975679119139505896402392930740818325204792270839392437939676143943326596475613977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P03AtanH0_exact : hsum (-q11EdgeS002G025082P03AtanDown ^ 2) 0 6 = q11EdgeS002G025082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114950324655 : Int) * (114950324655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13213577138289900869025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P03AtanDown ^ 2) = (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) := pow_two q11EdgeS002G025082P03AtanDown
  have hBridge8 : (q11EdgeS002G025082P03AtanDown ^ 2) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P03AtanDown ^ 2)) = N3.frac (-13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P03AtanH0 = N3.frac (198113537810738412077160275094416995061541975679119139505896402392930740818325204792270839392437939676143943326596475613977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff6ff1d8716956bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P03AtanH1 = N3.frac (163400749340165388286656196462522940347042954913017056659106222723082246236741561868874906304565397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59c407f3fd689b7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13213577138289900869025 : Int) * (163400749340165388286656196462522940347042954913017056659106222723082246236741561868874906304565397 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-719702801953549326345501149814919261845370368731070982064368060699126076971567194211852810132673344420600915305081375975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH1) = N3.frac (-719702801953549326345501149814919261845370368731070982064368060699126076971567194211852810132673344420600915305081375975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-719702801953549326345501149814919261845370368731070982064368060699126076971567194211852810132673344420600915305081375975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198113537810738412077160275094416995061541975679119139505896402392930740818325204792270839392437939676143943326596475613977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH1)) = N3.frac (198113537810738412077160275094416995061541975679119139505896402392930740818325204792270839392437939676143943326596475613977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198113537810738412077160275094416995061541975679119139505896402392930740818325204792270839392437939676143943326596475613977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198113537810738412077160275094416995061541975679119139505896402392930740818325204792270839392437939676143943326596475613977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P03AtanDown ^ 2)) * q11EdgeS002G025082P03AtanH1)) = q11EdgeS002G025082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P03AtanDown ^ 2) 0 5 q11EdgeS002G025082P03AtanH1 q11EdgeS002G025082P03AtanH0 q11EdgeS002G025082P03AtanH1_exact hBridge33
theorem q11EdgeS002G025082P03AtanP0_exact : (q11EdgeS002G025082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G025082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3b79a5218fed7ff4 : q11EdgeS002G025082P03AtanP1 = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P03AtanP1_exact : (q11EdgeS002G025082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G025082P03AtanP1 = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b79a5218fed7ff4
  have hBridge2 : q11EdgeS002G025082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114950324655 : Int) * (114950324655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13213577138289900869025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P03AtanDown ^ 2) = (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) := pow_two q11EdgeS002G025082P03AtanDown
  have hBridge10 : (q11EdgeS002G025082P03AtanDown ^ 2) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13213577138289900869025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13213577138289900869025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P03AtanP0 * (q11EdgeS002G025082P03AtanDown ^ 2)) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13213577138289900869025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13213577138289900869025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P03AtanP0 * (q11EdgeS002G025082P03AtanDown ^ 2)) = q11EdgeS002G025082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P03AtanDown ^ 2) 0 q11EdgeS002G025082P03AtanP0 q11EdgeS002G025082P03AtanP1 q11EdgeS002G025082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3d9664cd851f9fbe : q11EdgeS002G025082P03AtanP2 = N3.frac (174598620789537526034554187214761450204450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P03AtanP2_exact : (q11EdgeS002G025082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G025082P03AtanP2 = N3.frac (174598620789537526034554187214761450204450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d9664cd851f9fbe
  have hBridge2 : q11EdgeS002G025082P03AtanP1 = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b79a5218fed7ff4
  have hBridge3 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114950324655 : Int) * (114950324655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13213577138289900869025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P03AtanDown ^ 2) = (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) := pow_two q11EdgeS002G025082P03AtanDown
  have hBridge10 : (q11EdgeS002G025082P03AtanDown ^ 2) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13213577138289900869025 : Int) * (13213577138289900869025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (174598620789537526034554187214761450204450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P03AtanP1 * (q11EdgeS002G025082P03AtanDown ^ 2)) = N3.frac (174598620789537526034554187214761450204450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174598620789537526034554187214761450204450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (174598620789537526034554187214761450204450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P03AtanP1 * (q11EdgeS002G025082P03AtanDown ^ 2)) = q11EdgeS002G025082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P03AtanDown ^ 2) 1 q11EdgeS002G025082P03AtanP1 q11EdgeS002G025082P03AtanP2 q11EdgeS002G025082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6143dec012273d0c : q11EdgeS002G025082P03AtanP3 = N3.frac (2307072344041580855500718366628409615597266093072150750110204390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P03AtanP3_exact : (q11EdgeS002G025082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G025082P03AtanP3 = N3.frac (2307072344041580855500718366628409615597266093072150750110204390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6143dec012273d0c
  have hBridge2 : q11EdgeS002G025082P03AtanP2 = N3.frac (174598620789537526034554187214761450204450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d9664cd851f9fbe
  have hBridge3 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114950324655 : Int) * (114950324655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13213577138289900869025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P03AtanDown ^ 2) = (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) := pow_two q11EdgeS002G025082P03AtanDown
  have hBridge10 : (q11EdgeS002G025082P03AtanDown ^ 2) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174598620789537526034554187214761450204450625 : Int) * (13213577138289900869025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2307072344041580855500718366628409615597266093072150750110204390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P03AtanP2 * (q11EdgeS002G025082P03AtanDown ^ 2)) = N3.frac (2307072344041580855500718366628409615597266093072150750110204390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2307072344041580855500718366628409615597266093072150750110204390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2307072344041580855500718366628409615597266093072150750110204390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P03AtanP2 * (q11EdgeS002G025082P03AtanDown ^ 2)) = q11EdgeS002G025082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P03AtanDown ^ 2) 2 q11EdgeS002G025082P03AtanP2 q11EdgeS002G025082P03AtanP3 q11EdgeS002G025082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7bc7a96b9d7d1da3 : q11EdgeS002G025082P03AtanP4 = N3.frac (30484678381608725591063971822602316643952757969536064970941530750952475398612558062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P03AtanP4_exact : (q11EdgeS002G025082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G025082P03AtanP4 = N3.frac (30484678381608725591063971822602316643952757969536064970941530750952475398612558062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7bc7a96b9d7d1da3
  have hBridge2 : q11EdgeS002G025082P03AtanP3 = N3.frac (2307072344041580855500718366628409615597266093072150750110204390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6143dec012273d0c
  have hBridge3 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114950324655 : Int) * (114950324655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13213577138289900869025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P03AtanDown ^ 2) = (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) := pow_two q11EdgeS002G025082P03AtanDown
  have hBridge10 : (q11EdgeS002G025082P03AtanDown ^ 2) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2307072344041580855500718366628409615597266093072150750110204390625 : Int) * (13213577138289900869025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (30484678381608725591063971822602316643952757969536064970941530750952475398612558062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P03AtanP3 * (q11EdgeS002G025082P03AtanDown ^ 2)) = N3.frac (30484678381608725591063971822602316643952757969536064970941530750952475398612558062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30484678381608725591063971822602316643952757969536064970941530750952475398612558062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (30484678381608725591063971822602316643952757969536064970941530750952475398612558062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P03AtanP3 * (q11EdgeS002G025082P03AtanDown ^ 2)) = q11EdgeS002G025082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P03AtanDown ^ 2) 3 q11EdgeS002G025082P03AtanP3 q11EdgeS002G025082P03AtanP4 q11EdgeS002G025082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4aa95904bc040166 : q11EdgeS002G025082P03AtanP5 = N3.frac (402811649331345430886174435296986365078111573390369174612929644776664411788779217604041842556241512791025390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P03AtanP5_exact : (q11EdgeS002G025082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G025082P03AtanP5 = N3.frac (402811649331345430886174435296986365078111573390369174612929644776664411788779217604041842556241512791025390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4aa95904bc040166
  have hBridge2 : q11EdgeS002G025082P03AtanP4 = N3.frac (30484678381608725591063971822602316643952757969536064970941530750952475398612558062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7bc7a96b9d7d1da3
  have hBridge3 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114950324655 : Int) * (114950324655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13213577138289900869025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P03AtanDown ^ 2) = (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) := pow_two q11EdgeS002G025082P03AtanDown
  have hBridge10 : (q11EdgeS002G025082P03AtanDown ^ 2) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30484678381608725591063971822602316643952757969536064970941530750952475398612558062890625 : Int) * (13213577138289900869025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (402811649331345430886174435296986365078111573390369174612929644776664411788779217604041842556241512791025390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P03AtanP4 * (q11EdgeS002G025082P03AtanDown ^ 2)) = N3.frac (402811649331345430886174435296986365078111573390369174612929644776664411788779217604041842556241512791025390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (402811649331345430886174435296986365078111573390369174612929644776664411788779217604041842556241512791025390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (402811649331345430886174435296986365078111573390369174612929644776664411788779217604041842556241512791025390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P03AtanP4 * (q11EdgeS002G025082P03AtanDown ^ 2)) = q11EdgeS002G025082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P03AtanDown ^ 2) 4 q11EdgeS002G025082P03AtanP4 q11EdgeS002G025082P03AtanP5 q11EdgeS002G025082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_809aa702a6a03798 : q11EdgeS002G025082P03AtanP6 = N3.frac (5322582800641514419532864199106684318544191651563911732177115242709254259532370319680651977123819641131544315135918445213027587890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P03AtanP6_exact : (q11EdgeS002G025082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G025082P03AtanP6 = N3.frac (5322582800641514419532864199106684318544191651563911732177115242709254259532370319680651977123819641131544315135918445213027587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_809aa702a6a03798
  have hBridge2 : q11EdgeS002G025082P03AtanP5 = N3.frac (402811649331345430886174435296986365078111573390369174612929644776664411788779217604041842556241512791025390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4aa95904bc040166
  have hBridge3 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114950324655 : Int) * (114950324655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13213577138289900869025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P03AtanDown ^ 2) = (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanDown) := pow_two q11EdgeS002G025082P03AtanDown
  have hBridge10 : (q11EdgeS002G025082P03AtanDown ^ 2) = N3.frac (13213577138289900869025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (402811649331345430886174435296986365078111573390369174612929644776664411788779217604041842556241512791025390625 : Int) * (13213577138289900869025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5322582800641514419532864199106684318544191651563911732177115242709254259532370319680651977123819641131544315135918445213027587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P03AtanP5 * (q11EdgeS002G025082P03AtanDown ^ 2)) = N3.frac (5322582800641514419532864199106684318544191651563911732177115242709254259532370319680651977123819641131544315135918445213027587890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5322582800641514419532864199106684318544191651563911732177115242709254259532370319680651977123819641131544315135918445213027587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5322582800641514419532864199106684318544191651563911732177115242709254259532370319680651977123819641131544315135918445213027587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P03AtanP5 * (q11EdgeS002G025082P03AtanDown ^ 2)) = q11EdgeS002G025082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P03AtanDown ^ 2) 5 q11EdgeS002G025082P03AtanP5 q11EdgeS002G025082P03AtanP6 q11EdgeS002G025082P03AtanP5_exact hBridge19
def q11EdgeS002G025082P03AtanSeries : QI := ⟨((357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405 : Rat) / (1001 * 2 ^ 520)), ((357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G025082P03AtanShifted : QI := ⟨((357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405 : Rat) / (1001 * 2 ^ 520)), ((357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G025082P03AtanPositive : QI := ⟨((480564728471270246354126107710079496495876293063442254520851556671519060016345143092670546883830161583019283720463203075732882055439907537807058371570945123994813350954156173 : Rat) / (95462799072265625 * 2 ^ 520)), ((480564728471577242941847907655596887633684814770019432533336146920924095837867827353382403734653499438361185344362859773951563070545895628806646782680825543827707342977482611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G025082P03AtanValue : QI := ⟨((1612574579189 : Rat) / 1099511627776), ((1612574579191 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7f1c1e4f025d8c4f : q11EdgeS002G025082P03AtanSeries.lo = N3.frac (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d791ab440a17df6 : q11EdgeS002G025082P03AtanSeries.hi = N3.frac (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P03AtanSeries_exact : atser q11EdgeS002G025082P03AtanRatio = q11EdgeS002G025082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082P03AtanRatio q11EdgeS002G025082P03AtanDown q11EdgeS002G025082P03AtanUp q11EdgeS002G025082P03AtanH0 q11EdgeS002G025082P03AtanP6 q11EdgeS002G025082P03AtanSeries
    q11EdgeS002G025082P03AtanDown_exact q11EdgeS002G025082P03AtanUp_exact q11EdgeS002G025082P03AtanH0_exact q11EdgeS002G025082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P03AtanDown = N3.frac (114950324655) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082P03AtanUp = N3.frac (7184395291) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G025082P03AtanH0 = N3.frac (198113537810738412077160275094416995061541975679119139505896402392930740818325204792270839392437939676143943326596475613977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff6ff1d8716956bb
  have hBridge7 : q11EdgeS002G025082P03AtanP6 = N3.frac (5322582800641514419532864199106684318544191651563911732177115242709254259532370319680651977123819641131544315135918445213027587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_809aa702a6a03798
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (114950324655 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114950324655 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G025082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (114950324655 : Int) * (198113537810738412077160275094416995061541975679119139505896402392930740818325204792270839392437939676143943326596475613977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (22773215489894998413548746532572344360273781809224859190627027741863907533996142664240894822850104117712051843904185568005446605702935 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanH0) = N3.frac (22773215489894998413548746532572344360273781809224859190627027741863907533996142664240894822850104117712051843904185568005446605702935) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (114950324655 : Int) * (5322582800641514419532864199106684318544191651563911732177115242709254259532370319680651977123819641131544315135918445213027587890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (611832620936861224796166613129339923397252267311812292095522807110777898906187596728977080692450700881736610586393455728840351863498890380859375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanP6) = N3.frac (611832620936861224796166613129339923397252267311812292095522807110777898906187596728977080692450700881736610586393455728840351863498890380859375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (611832620936861224796166613129339923397252267311812292095522807110777898906187596728977080692450700881736610586393455728840351863498890380859375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (611832620936861224796166613129339923397252267311812292095522807110777898906187596728977080692450700881736610586393455728840351863498890380859375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanP6) / (13 : Rat)) = N3.frac (611832620936861224796166613129339923397252267311812292095522807110777898906187596728977080692450700881736610586393455728840351863498890380859375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((22773215489894998413548746532572344360273781809224859190627027741863907533996142664240894822850104117712051843904185568005446605702935 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (611832620936861224796166613129339923397252267311812292095522807110777898906187596728977080692450700881736610586393455728840351863498890380859375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanH0) - ((q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanP6) / (13 : Rat))) = N3.frac (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((22773215489894998413548746532572344360273781809224859190627027741863907533996142664240894822850104117712051843904185568005446605702935 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (611832620936861224796166613129339923397252267311812292095522807110777898906187596728977080692450700881736610586393455728840351863498890380859375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (357904666618011548811633550357141184968207673397577359019903331876945886252285470828645098747303525019516191071634733919506315479921878751286901993068681917155 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanH0) + ((q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanP6) / (13 : Rat))) = N3.frac (357904666618011548811633550357141184968207673397577359019903331876945886252285470828645098747303525019516191071634733919506315479921878751286901993068681917155) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7184395291 : Int) * 1099511627776 - (114950324655 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G025082P03AtanUp - q11EdgeS002G025082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((357904666618011548811633550357141184968207673397577359019903331876945886252285470828645098747303525019516191071634733919506315479921878751286901993068681917155 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanH0) + ((q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P03AtanUp - q11EdgeS002G025082P03AtanDown)) = N3.frac (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G025082P03AtanSeries.lo = N3.frac (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f1c1e4f025d8c4f
  have hBridge52 : q11EdgeS002G025082P03AtanSeries.hi = N3.frac (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d791ab440a17df6
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanH0) - ((q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanP6) / (13 : Rat))) = q11EdgeS002G025082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanH0) + ((q11EdgeS002G025082P03AtanDown * q11EdgeS002G025082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P03AtanUp - q11EdgeS002G025082P03AtanDown)) = q11EdgeS002G025082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9ba9e15402346847 : q11EdgeS002G025082P03AtanShifted.lo = N3.frac (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f0de7b0752eabc8 : q11EdgeS002G025082P03AtanShifted.hi = N3.frac (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P03AtanShifted_exact : atanS q11EdgeS002G025082P03AtanReduced = q11EdgeS002G025082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082P03AtanReduced q11EdgeS002G025082P03AtanRatio q11EdgeS002G025082P03AtanIndex q11EdgeS002G025082P03AtanSeries q11EdgeS002G025082P03AtanShifted
    q11EdgeS002G025082P03AtanIndex_exact q11EdgeS002G025082P03AtanRatio_exact q11EdgeS002G025082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P03AtanSeries.lo = N3.frac (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f1c1e4f025d8c4f
  have hBridge5 : q11EdgeS002G025082P03AtanSeries.hi = N3.frac (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d791ab440a17df6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G025082P03AtanSeries.lo) = N3.frac (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G025082P03AtanSeries.hi) = N3.frac (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G025082P03AtanShifted.lo = N3.frac (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ba9e15402346847
  have hBridge17 : q11EdgeS002G025082P03AtanShifted.hi = N3.frac (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f0de7b0752eabc8
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G025082P03AtanSeries.lo) = q11EdgeS002G025082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G025082P03AtanSeries.hi) = q11EdgeS002G025082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G025082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_abd0e97f493b3df6 : q11EdgeS002G025082P03AtanPositive.lo = N3.frac (480564728471270246354126107710079496495876293063442254520851556671519060016345143092670546883830161583019283720463203075732882055439907537807058371570945123994813350954156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67f803e9485abf98 : q11EdgeS002G025082P03AtanPositive.hi = N3.frac (480564728471577242941847907655596887633684814770019432533336146920924095837867827353382403734653499438361185344362859773951563070545895628806646782680825543827707342977482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P03AtanPositive_exact : atanP q11EdgeS002G025082P03AtanMagnitude = q11EdgeS002G025082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082P03AtanMagnitude q11EdgeS002G025082P03AtanReduced q11EdgeS002G025082P03AtanShifted q11EdgeS002G025082P03AtanPositive
    q11EdgeS002G025082P03AtanReduced_exact q11EdgeS002G025082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P03AtanMagnitude = N3.frac (740125846322466521573) (77377723137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (77377723137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77377723137499999999 rfl
  have hInt7 : (1 : Int) * 77377723137500000000 < (740125846322466521573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662748123184966521572 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082P03AtanShifted.lo = N3.frac (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ba9e15402346847
  have hBridge24 : q11EdgeS002G025082P03AtanShifted.hi = N3.frac (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f0de7b0752eabc8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (357904666621136419110499858580754163795230632869631705760710967998955902368870467939203684133043951428682746534765720677558843509440222174941869566660278383331 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (480564728471270246354126107710079496495876293063442254520851556671519060016345143092670546883830161583019283720463203075732882055439907537807058371570945123994813350954156173 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P03AtanShifted.hi) = N3.frac (480564728471270246354126107710079496495876293063442254520851556671519060016345143092670546883830161583019283720463203075732882055439907537807058371570945123994813350954156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (357904666617917326588009273728522575309785755049374182170737312783963175739990411032213545857407262549089553663698946481476010887739637337099923163950029573405 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (480564728471577242941847907655596887633684814770019432533336146920924095837867827353382403734653499438361185344362859773951563070545895628806646782680825543827707342977482611 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P03AtanShifted.lo) = N3.frac (480564728471577242941847907655596887633684814770019432533336146920924095837867827353382403734653499438361185344362859773951563070545895628806646782680825543827707342977482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082P03AtanPositive.lo = N3.frac (480564728471270246354126107710079496495876293063442254520851556671519060016345143092670546883830161583019283720463203075732882055439907537807058371570945123994813350954156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abd0e97f493b3df6
  have hBridge46 : q11EdgeS002G025082P03AtanPositive.hi = N3.frac (480564728471577242941847907655596887633684814770019432533336146920924095837867827353382403734653499438361185344362859773951563070545895628806646782680825543827707342977482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67f803e9485abf98
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (480564728471270246354126107710079496495876293063442254520851556671519060016345143092670546883830161583019283720463203075732882055439907537807058371570945123994813350954156173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (480564728471270246354126107710079496495876293063442254520851556671519060016345143092670546883830161583019283720463203075732882055439907537807058371570945123994813350954156173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P03AtanShifted.hi) = q11EdgeS002G025082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (480564728471577242941847907655596887633684814770019432533336146920924095837867827353382403734653499438361185344362859773951563070545895628806646782680825543827707342977482611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (480564728471577242941847907655596887633684814770019432533336146920924095837867827353382403734653499438361185344362859773951563070545895628806646782680825543827707342977482611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P03AtanShifted.lo) = q11EdgeS002G025082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082P03AtanValue_exact : atanI q11EdgeS002G025082P03AtanArgument = q11EdgeS002G025082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082P03AtanArgument q11EdgeS002G025082P03AtanMagnitude q11EdgeS002G025082P03AtanPositive q11EdgeS002G025082P03AtanValue
    q11EdgeS002G025082P03AtanMagnitude_exact q11EdgeS002G025082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P03AtanArgument = N3.frac (740125846322466521573) (77377723137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (77377723137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77377723137499999999 rfl
  have hInt7 : (0 : Int) * 77377723137500000000 ≤ (740125846322466521573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740125846322466521573 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P03AtanPositive.lo = N3.frac (480564728471270246354126107710079496495876293063442254520851556671519060016345143092670546883830161583019283720463203075732882055439907537807058371570945123994813350954156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abd0e97f493b3df6
  have hBridge10 : q11EdgeS002G025082P03AtanPositive.hi = N3.frac (480564728471577242941847907655596887633684814770019432533336146920924095837867827353382403734653499438361185344362859773951563070545895628806646782680825543827707342977482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67f803e9485abf98
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1612574579189 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (480564728471270246354126107710079496495876293063442254520851556671519060016345143092670546883830161583019283720463203075732882055439907537807058371570945123994813350954156173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38278366240118406824852338734268191264240442165356799070098627986667391565981888849950482070797938778176689298662603867258256068620278806199038861991376888901416527748661248 rfl
  have hInt13 : (480564728471270246354126107710079496495876293063442254520851556671519060016345143092670546883830161583019283720463203075732882055439907537807058371570945123994813350954156173 : Int) * 1099511627776 < ((1612574579189 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 289388033610285394363467949918174483872645426643553986357178837959755601454126034093864854171025067352627067782506159240764391311622849038439146749705160711098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G025082P03AtanPositive.lo) = N3.frac (1612574579189) 1099511627776 := root129_rdn_cert (1612574579189 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1612574579191 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (480564728471577242941847907655596887633684814770019432533336146920924095837867827353382403734653499438361185344362859773951563070545895628806646782680825543827707342977482611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 48158284277388439172986894530549955130257015235894288882529913694240384950062856458400556965550004160542213363497403290128619788205419807010956457470386367319828135344603135 rfl
  have hInt17 : (480564728471577242941847907655596887633684814770019432533336146920924095837867827353382403734653499438361185344362859773951563070545895628806646782680825543827707342977482611 : Int) * 1099511627776 ≤ (1612574579191 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 279508115573015362015333394121892720006628853573016496544747552252182608070045066485414779276273001970261543717671359817894027592037708037627229154226151232680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G025082P03AtanPositive.hi) = N3.frac (1612574579191) 1099511627776 := root129_rup_cert (1612574579191 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082P03AtanValue.lo = N3.frac (1612574579189) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G025082P03AtanValue.hi = N3.frac (1612574579191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1612574579189 : Int) * 1099511627776 = (1612574579189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082P03AtanPositive.lo) = q11EdgeS002G025082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1612574579191 : Int) * 1099511627776 = (1612574579191 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082P03AtanPositive.hi) = q11EdgeS002G025082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082P03 : EV := ⟨⟨((-530197193049 : Rat) / 1099511627776), ((-530197193041 : Rat) / 1099511627776)⟩, ⟨((315237818913 : Rat) / 549755813888), ((1260951275659 : Rat) / 2199023255552)⟩, ⟨((1612574579189 : Rat) / 1099511627776), ((1612574579191 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G025082P03AtU_exact : edge q11EdgeS002G025082P03U q11EdgeS002G025082Y = q11EdgeS002G025082P03 := by
  refine q11Edge082_exact q11EdgeS002G025082P03U q11EdgeS002G025082Y q11EdgeS002G025082P03LogArgument q11EdgeS002G025082P03AtanArgument q11EdgeS002G025082P03LogValue q11EdgeS002G025082P03AtanValue q11EdgeS002G025082P03
    q11EdgeS002G025082P03LogArgument_exact q11EdgeS002G025082P03AtanArgument_exact q11EdgeS002G025082P03LogValue_exact q11EdgeS002G025082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P03U = N3.frac (2220377538967399564719) (1258220408968782811250) := rfl
  have hBridge5 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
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
  have hInt17 : 0 < (1258220408968782811250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258220408968782811249 rfl
  have hInt18 : (0 : Int) * 1258220408968782811250 ≤ (2220377538967399564719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2220377538967399564719 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082P03LogValue.lo = N3.frac (315237818913) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G025082P03LogValue.hi = N3.frac (1260951275659) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (315237818913 : Int) * (549755813888 : Int) = (315237818913 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P03LogValue.lo) = N3.frac (315237818913) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1260951275659 : Int) * (2199023255552 : Int) = (1260951275659 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P03LogValue.hi) = N3.frac (1260951275659) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082P03AtanValue.lo = N3.frac (1612574579189) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G025082P03AtanValue.hi = N3.frac (1612574579191) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((315237818913 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-234517994975 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P03LogValue.lo) - (1 : Rat)) = N3.frac (-234517994975) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1258220408968782811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27668559399325016367337937305600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2220377538967399564719 : Int) * (-234517994975 : Int) * (27668559399325016367337937305600 : Int) = (-20828739541046379112303505171481 : Int) * 1258220408968782811250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P03LogValue.lo) - (1 : Rat))) = N3.frac (-20828739541046379112303505171481) (27668559399325016367337937305600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (1612574579189 : Int) * (37757313590781954649751552 : Int) = (10216486025686982365078125 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082P03AtanValue.lo) = N3.frac (10216486025686982365078125) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27668559399325016367337937305600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27668559399325016367337937305600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20828739541046379112303505171481 : Int) * 37757313590781954649751552 + (10216486025686982365078125 : Int) * 27668559399325016367337937305600) * (27668559399325016367337937305600 : Int) = (-13342098581422958435174255171481 : Int) * 27668559399325016367337937305600 * 37757313590781954649751552 := rfl
  have hBridge57 : ((q11EdgeS002G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P03AtanValue.lo)) = N3.frac (-13342098581422958435174255171481) (27668559399325016367337937305600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1260951275659 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-938071979893 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P03LogValue.hi) - (1 : Rat)) = N3.frac (-938071979893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1258220408968782811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2766855939932501636733793730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2220377538967399564719 : Int) * (-938071979893 : Int) * (2766855939932501636733793730560000 : Int) = (-2082873954089095268457578720195067 : Int) * 1258220408968782811250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2082873954089095268457578720195067) (2766855939932501636733793730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (1612574579191 : Int) * (37757313590781954649751552 : Int) = (10216486025699653389609375 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082P03AtanValue.hi) = N3.frac (10216486025699653389609375) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2766855939932501636733793730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2766855939932501636733793730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2082873954089095268457578720195067 : Int) * 37757313590781954649751552 + (10216486025699653389609375 : Int) * 2766855939932501636733793730560000) * (2766855939932501636733793730560000 : Int) = (-1334209858125824668067003720195067 : Int) * 2766855939932501636733793730560000 * 37757313590781954649751552 := rfl
  have hBridge77 : ((q11EdgeS002G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P03AtanValue.hi)) = N3.frac (-1334209858125824668067003720195067) (2766855939932501636733793730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27668559399325016367337937305600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-530197193049 : Int) * 27668559399325016367337937305600 ≤ (-13342098581422958435174255171481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23431679812521966035201786118144 rfl
  have hInt80 : (-13342098581422958435174255171481 : Int) * 1099511627776 < ((-530197193049 : Int)+1) * 27668559399325016367337937305600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4236879586803050332136151187455 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P03AtanValue.lo))) = N3.frac (-530197193049) 1099511627776 := root129_rdn_cert (-530197193049 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2766855939932501636733793730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-530197193041 : Int)-1) * 2766855939932501636733793730560000 < (-1334209858125824668067003720195067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085425332602045100003893348139007 rfl
  have hInt84 : (-1334209858125824668067003720195067 : Int) * 1099511627776 ≤ (-530197193041 : Int) * 2766855939932501636733793730560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1681430607330456536729900382420992 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P03AtanValue.hi))) = N3.frac (-530197193041) 1099511627776 := root129_rup_cert (-530197193041 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082P03.g.lo = N3.frac (-530197193049) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-530197193049 : Int) * 1099511627776 = (-530197193049 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P03AtanValue.lo))) = q11EdgeS002G025082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082P03.g.hi = N3.frac (-530197193041) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-530197193041 : Int) * 1099511627776 = (-530197193041 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P03AtanValue.hi))) = q11EdgeS002G025082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082P03.l.lo = N3.frac (315237818913) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (315237818913 : Int) * 549755813888 = (315237818913 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P03LogValue.lo) = q11EdgeS002G025082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082P03.l.hi = N3.frac (1260951275659) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1260951275659 : Int) * 2199023255552 = (1260951275659 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P03LogValue.hi) = q11EdgeS002G025082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082P03.a.lo = N3.frac (1612574579189) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1612574579189 : Int) * 1099511627776 = (1612574579189 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G025082P03AtanValue.lo = q11EdgeS002G025082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082P03.a.hi = N3.frac (1612574579191) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1612574579191 : Int) * 1099511627776 = (1612574579191 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G025082P03AtanValue.hi = q11EdgeS002G025082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082P03_exact : edge (q11EdgeS002G025082X - pinnedEdge 3) q11EdgeS002G025082Y = q11EdgeS002G025082P03 := by
  rw [q11EdgeS002G025082P03U_exact]
  exact q11EdgeS002G025082P03AtU_exact

end Li2Lean.P0.Q11Data
end
